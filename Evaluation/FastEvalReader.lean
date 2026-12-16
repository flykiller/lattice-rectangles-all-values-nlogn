import FastEvalAll
namespace Rectangles.Analysis.Digits.Fast.NodeEval
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k : ℕ} {w p : Bool}


open Direct
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources
  LeafBank.material Box.model Regular.samples

def makeEval (n q j N : ℕ) (h : Fin n → Fin orders) (u : Bool → Fin orders → VecZ) :
    Direct.Evaluator :=
  let T := rows n N
  let V := fun w => u w ∘ h
  let b := Catalogue.rowWidth n N
  let e := Catalogue.sampleWidth n N
  let g := Catalogue.width n q N
  let f := LeafBank.keepWidth j n N
  let c := Direct.bits N
  fun _ t w p x m v =>
    rounded c (computeQ n q h N t x.toNat m (c+7) b e g f w p T (V w) v)

def initEval (N : ℕ) (u : Bool → Fin orders → VecZ) : Direct.Evaluator :=
  let j := Catalogue.bitsQ Catalogue.columns
  makeEval (Nodal.stepsFor j+1) (6*(Nodal.stepsFor j+1)) j N Catalogue.orderIndex u

theorem initEq (N : ℕ) (u : Bool → Fin orders → VecZ) :
    initEval N u = makeEval orders Build.Q matrixBits N id u := by
  have he : ∀ (n : ℕ) (h : n = orders),
      makeEval n Build.Q matrixBits N (Fin.cast h) u = makeEval orders Build.Q matrixBits N id u := by
    intro n h
    subst n
    rfl
  have hq : 6*(Nodal.stepsFor (Catalogue.bitsQ Catalogue.columns)+1) = Build.Q := by rw [Catalogue.bitsEq]
  simp only [initEval,hq]
  conv => lhs; arg 3; rw [Catalogue.bitsEq]
  exact he _ Catalogue.orderEq

theorem modelAccurate (hn : 2^32 ≤ N) : Direct.accurateAt N (initEval N (Regular.samples N)) := by
  intro t m w p q hm hv i a u
  obtain ⟨hd,hf⟩ := loadedFits hn hm hv t i w
  rw [initEq]
  simp only [makeEval,Catalogue.rowWidthEq,Catalogue.widthEq,Catalogue.sampleWidthEq,
    LeafBank.keepEq,Int.toNat_natCast,Function.comp_id]
  exact finishBound (computeError (by omega : 2 ≤ N) hd t a.1 _ w p u hf)

theorem modelReader (hn : 2^32 ≤ N) :
    Direct.onValid N (reader (Direct.bits N)
      (gatherNodes (Direct.sources N) N (initEval N (Regular.samples N)))) :=
  Direct.readerValid hn (modelAccurate hn)
