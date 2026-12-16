import FastRootBank
import FastTransferReport
section
open Lean Rectangles.Analysis Rectangles.Analysis.Digits.Fast
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
namespace RootProof
open Rectangles.RegReplay (Work substNames)
partial def visit (scope : Name) (env : Environment) (n : Name) : StateM Work Unit := do
  let w ← get
  if w.seen.contains n || w.renames.contains n then return
  modify fun s => {s with seen := s.seen.insert n}
  unless (`Rectangles).isPrefixOf n || (`Resampled).isPrefixOf n || (`Reachable).isPrefixOf n || (`_private).isPrefixOf n do return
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
end RootProof

run_cmd do
  Elab.Command.liftCoreM do
    RootProof.specialize ``NodeEval.answers
      [(``Single.build,``RootBank.build),(``Single.exactPoint,``RootBank.exactPoint),
       (``Single.pointValid,``RootBank.pointValid),(``Single.readEq,``RootBank.readEq)] `SplitRoots

end
namespace Rectangles.Analysis.Digits.Fast.RootBank
open Line Line.Fixed Safe Far Level Single
open Online Transfer
open Rectangles.Analysis.Line.Nodal (orders)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W : ℕ} {w p : Bool}

def loadTables (n q N c j rowBits leafBits regBits boxBits : ℕ) (h : Fin n → Fin orders)
    (w p : Bool) (A : PreparedZ) (T : RowTables) (u : Fin n → VecZ) : Online.Ready :=
  let m := Interp.mass n u
  let a := c+1+extra (rotateCap n h N T)
  let f := endpointCap n q N m A w
  ⟨N,n,q,h,w,p,c,j,rowBits,leafBits,boxBits,a,A,T,Interp.prepare n N a,
    RootBank.build N N.sqrt (Single.needed N (Single.bits N.sqrt c)),
    Regular.build n N (c+extra (regularCap n N m T)) regBits u,
    Fields.build n N (c+extra (f+f)) regBits u⟩

def setupAt (m n q N b c : ℕ) (h : Fin n → Fin orders) (R : ReadZ)
    (w p : Bool) (cache : Cache) (u : Fin orders → VecZ) : Online.Ready :=
  let v := Catalogue.width n q N
  let B := Catalogue.bank n q v N Direction.computed
  let j := coeffBits N + 2
  let L := Level.make N B (Level.build (Catalogue.makeLine Catalogue.columns) b j N w p R) cache
  let T : RowTables := ⟨CyclicRow.build N 1,CyclicRow.build N 2,
    makePowers N n,Center.init N (denominator N) (c+1)⟩
  loadTables n q N c j (Catalogue.rowWidth n N) (Catalogue.leafWidth m n N)
    (Catalogue.sampleWidth n N) v h w p L T (u ∘ h)

def setup (N : ℕ) (w p : Bool) :=
  let m := Catalogue.bitsQ Catalogue.columns
  setupAt m (Nodal.stepsFor m+1) (6*(Nodal.stepsFor m+1)) N (Direct.bits N) (coeffBits N+7)
    Catalogue.orderIndex (NodeEval.nodes N) w p (LeafBank.material N w) (RegData.vector N w)

def prepare (N : ℕ) : Direct.Four :=
  ⟨RootBank.setup N false false,RootBank.setup N false true,RootBank.setup N true false,RootBank.setup N true true⟩

theorem answers (hn : 2^32 ≤ N) :
    let z := RootBank.prepare N
    ∀ s l r : ℕ, s < grid N → 1 ≤ l → r ≤ N.sqrt → ∀ w p : Bool,
      let a := Direct.query z s l r w p
      0 < a.den ∧ (l > r → Series.val a = 0) ∧
      ‖Series.val a - Rectangles.Paper.T06.sum N s l r w p‖^8 *
        (N:ℝ)^(if w then 19 else 23 : ℕ) ≤ 1 :=
  SplitRoots.Rectangles.Analysis.Digits.Fast.NodeEval.answers hn
