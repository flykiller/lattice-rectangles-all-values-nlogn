import FastLeafSpec
import Lean

-- Reuse the existing proofs with a different sampling rule. The original declarations
-- are left intact. Each specialized proof term is checked anew by the Lean kernel.
namespace Rectangles.RegReplay
open Lean
structure Work where
  seen : NameSet := {}
  renames : NameMap Name := {}
  pending : Array Declaration := #[]

def substNames (t : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .const c u => (t.find? c).map fun d => mkConst d u
    | _ => none

partial def visit (scope : Name) (env : Environment) (n : Name) : StateM Work Unit := do
  let w ← get
  if w.seen.contains n || w.renames.contains n then return
  modify fun s => {s with seen := s.seen.insert n}
  unless (`Rectangles).isPrefixOf n || (`Resampled).isPrefixOf n || (`_private).isPrefixOf n do return
  let some info := env.find? n | return
  let some val := info.value? (allowOpaque := true) | return
  let deps := info.type.getUsedConstants ++ val.getUsedConstants
  for x in deps do visit scope env x
  let s ← get
  let t := s.renames
  unless deps.any t.contains do return
  let m := scope ++ n
  let ty := substNames t info.type
  let body := substNames t val
  let decl ← match info with
    | .defnInfo d => pure (Declaration.defnDecl { d with name := m, type := ty, value := body, all := [m] })
    | .thmInfo d => pure (Declaration.thmDecl { d with name := m, type := ty, value := body, all := [m] })
    | _ => return
  set {s with renames := t.insert n m, pending := s.pending.push decl}

def specialize (root : Name) (pairs : List (Name × Name)) (scope : Name := `Resampled) : CoreM Unit := do
  let env ← getEnv
  let mut t : NameMap Name := {}
  for (n,m) in pairs do
    let _ ← getConstInfo n
    let _ ← getConstInfo m
    t := t.insert n m
  let (_,s) := (visit scope env root).run {renames := t}
  unless s.renames.contains root do throwError "Unchanged query"
  for decl in s.pending do
    try addDecl decl
    catch err => throwError "Kernel rejected {decl.getNames}: {err.toMessageData}"
  logInfo m!"Specialized {root} with fresh kernel checks"
end Rectangles.RegReplay



