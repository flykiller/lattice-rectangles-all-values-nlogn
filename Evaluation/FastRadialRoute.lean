import FastRadialNodes
import FastRadialReport
namespace Rectangles.Analysis.Digits.Fast.RadialNode
open Line Line.Fixed Safe Far Level Transfer
def setup (f : Radial.Builder) (N : ℕ) (w p : Bool) :=
  let m := Catalogue.bitsQ Catalogue.columns
  Radial.setupAt f m (Nodal.stepsFor m+1) (6*(Nodal.stepsFor m+1)) N (Direct.bits N) (coeffBits N+7)
    Catalogue.orderIndex (RadialNode.nodes N) w p (LeafBank.material N w) (RegData.vector N w)

def four (f : Radial.Builder) (N : ℕ) : Direct.Four :=
  ⟨RadialNode.setup f N false false,RadialNode.setup f N false true,RadialNode.setup f N true false,RadialNode.setup f N true true⟩

def prepare (N : ℕ) := four Radial.build N


section
open WidthProof
open Nodal (orders)
open Build
structure Storage (N W : ℕ) : Prop where
  widths : Sizes N (factor*precision N)
  source : ∀ u ∈ leafKeys N, ∀ i ≤ leafM N, ¬poleDigit N u i → ∀ (a : Fin orders) (w : Bool),
    let f := LeafBank.kernel orders N w u i a.val
    probeFits N (inputBits N) f ∧ MachineRound N W (inputBits N) f ∧
    Fixed.fits W (LeafBank.values N w u i a.val)
  regular : ∀ (i : Fin orders) (w : Bool),
    let f := RegData.remainder orders N w i.val
    probeFits N (Regular.sampleBits N) f ∧ MachineRound N W (Regular.sampleBits N) f ∧
    Fixed.fits W (RegData.vector N w i)
  phase : ∀ d (a : Fin orders),
    Fixed.fits W (LeafBank.readPhase orders (LeafBank.phases orders (phaseBits N)) d a)
  leaf : ∀ n ≤ leafM N, ∀ l ≤ N.sqrt, ∀ (w p : Bool) (x : ℝ), ∀ d < orders, ∀ j < d+1,
    let pair := fetchPair (Fixed.fetch N (LeafBank.material N w) (Nodal.leafKey N x l)) d j
    Fixed.fits W ((if p then pair.2 else pair.1).getD n 0)
  row : ∀ a ≤ precision N, ∀ i ≤ 514*Short.radius N, ∀ j ≤ 514*Short.radius N,
    ∀ k ≤ N.sqrt, ∀ d, d = 1 ∨ d = 2 → ∀ (p : Bool) (s : Fin (Nodal.stepsFor (Catalogue.bitsQ Catalogue.columns)+1)),
    let T := CyclicRow.build N d
    let V := Series.fetch (if p then T.weighted else T.plain) ⟨a,i,j,k⟩
    Fixed.fits W (V (Fin.cast Catalogue.orderEq s))
  box : ∀ z ∈ shapeCodes N, ∀ key ∈ keysZ N globalCap, ∀ t ∈ orderCodes (2^z.1) (2^z.2),
    ∀ (f : Words.FieldNo) (v : VecZ),
    let b := Box.fetch (2^z.1) (Box.getKeys N (Box.page (Direct.sources N).boxes z).pages key) t
    v ∈ b.sums.getD f.val #[] → Fixed.fits W v
  node : ∀ m, 0 < m → ∀ q, Nodal.valid N m q → ∀ t w p j,
    Fixed.fits W (RadialNode.nodes N t m w p q j)


end

end Rectangles.Analysis.Digits.Fast.RadialNode

section
open Lean Rectangles.Analysis Rectangles.Analysis.Digits.Fast
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
namespace NodeProof
open Rectangles.RegReplay (Work substNames)
partial def visit (scope : Name) (env : Environment) (n : Name) : StateM Work Unit := do
  let w ← get
  if w.seen.contains n || w.renames.contains n then return
  modify fun s => {s with seen := s.seen.insert n}
  unless (`Rectangles).isPrefixOf n || (`Resampled).isPrefixOf n || (`Reachable).isPrefixOf n || (`SignedRadii).isPrefixOf n || (`SplitRoots).isPrefixOf n || (`_private).isPrefixOf n do return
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
end NodeProof


run_cmd do
  Elab.Command.liftCoreM do
    NodeProof.specialize ``Radial.uniform
      [(``WidthProof.Storage,``RadialNode.Storage),(``WidthProof.Storage.mk,``RadialNode.Storage.mk),
       (``NodeEval.nodes,``RadialNode.nodes),(``NodeEval.nodesValid,``RadialNode.nodesValid),
       (``Radial.setup,``RadialNode.setup),(``Radial.four,``RadialNode.four),
       (``Radial.prepare,``RadialNode.prepare)] `WithRadialTable
end
