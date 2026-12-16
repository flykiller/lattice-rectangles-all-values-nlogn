import FastRadialBank
section
open Lean Rectangles.Analysis Rectangles.Analysis.Digits.Fast
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

run_cmd do
  Elab.Command.liftCoreM do
    RootProof.specialize ``NodeEval.answers
      [(``Single.build,``Radial.reference),(``Single.exactPoint,``Radial.exactPoint),
       (``Single.pointValid,``Radial.pointValid),(``Single.readEq,``Radial.readEq)] `SignedRadii

end
namespace Rectangles.Analysis.Digits.Fast.Radial
open Line Line.Fixed Safe Far Level Single
open Online Transfer
open Rectangles.Analysis.Line.Nodal (orders)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W : ℕ} {w p : Bool}

abbrev Builder := ℕ → ℕ → ℕ → Single.Bank

def loadTables (f : Builder) (n q N c j rowBits leafBits regBits boxBits : ℕ) (h : Fin n → Fin orders)
    (w p : Bool) (A : PreparedZ) (T : RowTables) (u : Fin n → VecZ) : Online.Ready :=
  let m := Interp.mass n u
  let a := c+1+extra (rotateCap n h N T)
  let budget := endpointCap n q N m A w
  ⟨N,n,q,h,w,p,c,j,rowBits,leafBits,boxBits,a,A,T,Interp.prepare n N a,
    f N N.sqrt (Single.needed N (Single.bits N.sqrt c)),
    Regular.build n N (c+extra (regularCap n N m T)) regBits u,
    Fields.build n N (c+extra (budget+budget)) regBits u⟩

def setupAt (f : Builder) (m n q N b c : ℕ) (h : Fin n → Fin orders) (R : ReadZ)
    (w p : Bool) (cache : Cache) (u : Fin orders → VecZ) : Online.Ready :=
  let v := Catalogue.width n q N
  let B := Catalogue.bank n q v N Direction.computed
  let j := coeffBits N + 2
  let L := Level.make N B (Level.build (Catalogue.makeLine Catalogue.columns) b j N w p R) cache
  let T : RowTables := ⟨CyclicRow.build N 1,CyclicRow.build N 2,
    makePowers N n,Center.init N (denominator N) (c+1)⟩
  loadTables f n q N c j (Catalogue.rowWidth n N) (Catalogue.leafWidth m n N)
    (Catalogue.sampleWidth n N) v h w p L T (u ∘ h)

def setup (f : Builder) (N : ℕ) (w p : Bool) :=
  let m := Catalogue.bitsQ Catalogue.columns
  setupAt f m (Nodal.stepsFor m+1) (6*(Nodal.stepsFor m+1)) N (Direct.bits N) (coeffBits N+7)
    Catalogue.orderIndex (NodeEval.nodes N) w p (LeafBank.material N w) (RegData.vector N w)

def four (f : Builder) (N : ℕ) : Direct.Four :=
  ⟨Radial.setup f N false false,Radial.setup f N false true,Radial.setup f N true false,Radial.setup f N true true⟩

def prepare (N : ℕ) := four Radial.build N

theorem setupEq (hn : 2^32 ≤ N) (w p : Bool) :
    Radial.setup Radial.build N w p = Radial.setup reference N w p := by
  simp only [Radial.setup,setupAt,loadTables,buildEq hn]

theorem answers (hn : 2^32 ≤ N) :
    let z := Radial.prepare N
    ∀ s l r : ℕ, s < grid N → 1 ≤ l → r ≤ N.sqrt → ∀ w p : Bool,
      let a := Direct.query z s l r w p
      0 < a.den ∧ (l > r → Series.val a = 0) ∧
      ‖Series.val a - Rectangles.Paper.T06.sum N s l r w p‖^8 *
        (N:ℝ)^(if w then 19 else 23 : ℕ) ≤ 1 := by
  have he : Radial.prepare N = four reference N := by
    simp only [Radial.prepare,four,setupEq hn]
  rw [he]
  exact SignedRadii.Rectangles.Analysis.Digits.Fast.NodeEval.answers hn
