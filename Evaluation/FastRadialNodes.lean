import FastRadialOne
import FastRadialRange
namespace Rectangles.Analysis.Digits.Fast.RadialNode
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
open NodeEval Direct
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k : ℕ} {w p : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources
  LeafBank.material Box.model Regular.samples
def newJobQ (V : Array VecZ) (n : ℕ) (h : Fin n → Fin orders) (N s m b c e : ℕ)
    (w p : Bool) (T : NodeEval.Rows) (u : Fin n → VecZ) : Level.Job → Fraction
  | .empty => ⟨0,0,1⟩
  | .one i => directOne V N s m c i w p
  | .row r => rowQ n h N s m b c e w p r (rowData n N s m c p r T) u

theorem newJobError (hn : 2^32 ≤ N) (hm : 0 < m) (s c : ℕ) (w p : Bool)
    (j : Level.Job) (hj : proper j) (hv : within N j) :
    ‖Series.val (newJobQ (cache N c) orders id N s m (Words.rowBits N) c (Regular.sampleBits N) w p
        (rows orders N) (Regular.samples N w) j) -
       ideal (Nodal.targetRow N ((s:ℝ)/m) w p) (Nodal.arrayRow N ((s:ℝ)/m) w p) j‖ ≤
       25*stepSize c := by
  have hc := small c
  cases j with
  | empty =>
    have hz : Series.val ⟨0,0,1⟩ = 0 := by simp [Series.val,Complex.ext_iff]
    rw [newJobQ,ideal,hz,sub_self,norm_zero]
    positivity
  | one i => exact (directOneError hn hm s c i hv w p).trans (by linarith)
  | row r =>
    rw [newJobQ,ideal,NodeEval.dataEq]
    have he := rowAccuracy (by omega : 2 ≤ N) s hm r hj.1 hj.2 w p c
    rw [Int.cast_natCast] at he
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (rowQError N s c hm w p r _) he).trans (by linarith))

def newComputeQ (Z : Array VecZ) (n q : ℕ) (h : Fin n → Fin orders) (N t s m c b e g f : ℕ)
    (w p : Bool) (T : NodeEval.Rows) (u : Fin n → VecZ) (v : Direct.Payload) : Fraction :=
  let x := newJobQ Z n h N s m b c e w p T u (pickJob N t s m v)
  match v with
    | .whole l j z => plusQ x (leafQ n N s m l j f p z)
    | .focused _ (.flat _) => x
    | .focused _ (.box C a _) => plusQ (blockQ n q N s m c e g w p C a u) x

theorem newComputeError (hn : 2^32 ≤ N) (hm : 0 < m) (t s c : ℕ) (w p : Bool) (v : Direct.Payload)
    (hv : NodeEval.fits N t s m v) (hr : within N (pickJob N t s m v)) :
    ‖Series.val (newComputeQ (cache N c) orders Build.Q id N t s m c (Words.rowBits N)
      (Regular.sampleBits N) (Words.boxBits N) (keepBits N) w p
      (rows orders N) (Regular.samples N w) v) -
      Direct.interpret N t ((s:ℝ)/m) w p v‖ ≤ 26*stepSize c := by
  have he := newJobError hn hm s c w p _ hv.1 hr
  have hc := small c
  have hu : 25*stepSize c ≤ 26*stepSize c := by linarith
  cases v with
  | whole l j z =>
    rw [newComputeQ,plusQEq,leafQEq _ _ _ _ hm,wholePart _ _ _ _ _ hm,add_sub_add_right_eq_sub]
    exact he.trans hu
  | focused k v =>
    obtain ⟨hk,ht⟩ := hv.2
    cases v with
    | flat z =>
      simp only [newComputeQ,Direct.interpret,packetValue,pickJob] at he ⊢
      rw [inCellEq hk ht] at he
      exact he.trans hu
    | box C a z =>
      rw [newComputeQ,plusQEq,Direct.interpret,packetValue]
      rw [pickJob,← NodeEval.mainPart,atPoint N s hm] at he
      exact (Level.sumPair (blockError N s c hm w p C a) he).trans (by linarith)


def newMakeEval (n q j N : ℕ) (h : Fin n → Fin orders) (u : Bool → Fin orders → VecZ) :
    Direct.Evaluator :=
  let T := rows n N
  let V := fun w => u w ∘ h
  let b := Catalogue.rowWidth n N
  let e := Catalogue.sampleWidth n N
  let g := Catalogue.width n q N
  let f := LeafBank.keepWidth j n N
  let c := Direct.bits N
  let Z := cache N (c+7)
  fun _ t w p x m v =>
    NodeEval.rounded c (newComputeQ Z n q h N t x.toNat m (c+7) b e g f w p T (V w) v)

def newInitEval (N : ℕ) (u : Bool → Fin orders → VecZ) : Direct.Evaluator :=
  let j := Catalogue.bitsQ Catalogue.columns
  newMakeEval (Nodal.stepsFor j+1) (6*(Nodal.stepsFor j+1)) j N Catalogue.orderIndex u

theorem newInitEq (N : ℕ) (u : Bool → Fin orders → VecZ) :
    newInitEval N u = newMakeEval orders Build.Q matrixBits N id u := by
  have he : ∀ (n : ℕ) (h : n = orders),
      newMakeEval n Build.Q matrixBits N (Fin.cast h) u = newMakeEval orders Build.Q matrixBits N id u := by
    intro n h
    subst n
    rfl
  have hq : 6*(Nodal.stepsFor (Catalogue.bitsQ Catalogue.columns)+1) = Build.Q := by rw [Catalogue.bitsEq]
  simp only [newInitEval,hq]
  conv => lhs; arg 3; rw [Catalogue.bitsEq]
  exact he _ Catalogue.orderEq

theorem newModelAccurate (hn : 2^32 ≤ N) : Direct.accurateAt N (newInitEval N (Regular.samples N)) := by
  intro t m w p q hm hv i a u
  obtain ⟨hd,hf⟩ := loadedFits hn hm hv t i w
  have hu := (loadedRange hn hm hv t i w).2
  rw [newInitEq]
  simp only [newMakeEval,Catalogue.rowWidthEq,Catalogue.widthEq,Catalogue.sampleWidthEq,
    LeafBank.keepEq,Int.toNat_natCast,Function.comp_id]
  exact finishBound (newComputeError hn hd t a.1 _ w p u hf hu)

theorem newModelReader (hn : 2^32 ≤ N) :
    Direct.onValid N (reader (Direct.bits N)
      (gatherNodes (Direct.sources N) N (newInitEval N (Regular.samples N)))) :=
  Direct.readerValid hn (newModelAccurate hn)



end Rectangles.Analysis.Digits.Fast.RadialNode
section
open Lean Rectangles.Analysis Rectangles.Analysis.Digits.Fast
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
run_cmd do
  Elab.Command.liftCoreM do
    Rectangles.RegReplay.extend ``RadialNode.newModelReader
      [(``Line.Nodal.regularValues,``RegData.values),
       (``Line.Nodal.regularError,``RegData.regularError),
       (``Regular.samples,``RegData.vector),
       (``Regular.samplesEq,``RegData.samplesEq)]

end
namespace Rectangles.Analysis.Digits.Fast.RadialNode
open Line Line.Fixed Safe Far Level Transfer
variable {N : ℕ}

def nodes (N : ℕ) : ReadZ :=
  Direct.gatherNodes (Direct.sources N) N (newInitEval N (RegData.vector N))

theorem nodesValid (hn : 2^32 ≤ N) :
    Direct.onValid N (reader (Direct.bits N) (RadialNode.nodes N)) :=
  Resampled.Rectangles.Analysis.Digits.Fast.RadialNode.newModelReader hn
