import FastPoleArithmetic
import FastTransferEval
namespace Rectangles.Analysis.Digits.Fast.TransferWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits RoundRaw powSmall vector rounding)
open Tensor (Cap)
open WidthProof (factor nodeWidth)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ factor Direct.sources NodeEval.nodes
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool} {C : ChildZ}
open Series (Fraction)
open Nodal (orders)
attribute [local irreducible] Transfer.line Catalogue.makeLine LeafBank.material

variable {x y : Fraction}
theorem Fr.neg (hx : Fr e x) : Fr e (Series.opposite x) :=
  ⟨by simpa only [Series.opposite,Scalar,CyclicRow.Width.Small,abs_neg] using hx.re,
   by simpa only [Series.opposite,Scalar,CyclicRow.Width.Small,abs_neg] using hx.im,hx.den,hx.pos⟩
theorem Fr.sub (hx : Fr e x) (hy : Fr f y) : Fr (e+f+1) (Parts.minus x y) :=
  hx.add hy.neg
theorem intFr {z : ℤ} (hz : Scalar e z) : Fr e (Parts.integer z) :=
  ⟨hz,zero _,one _,by change (0:ℤ) < 1; decide⟩
theorem dyadic {v : VecZ} (h : VectorFits e v) (hb : b ≤ e) : Fr e (Parts.dyadic b v) := by
  refine ⟨h.1,h.2,?_,?_⟩
  · simp only [Parts.dyadic,Transfer.ratio,Nat.cast_one,mul_one]
    exact (powSmall b).up hb
  · simp only [Parts.dyadic,Transfer.ratio,Nat.cast_one,mul_one]; positivity

theorem Fr.pow (hx : Fr e x) (k : ℕ) : Fr ((e+1)*k) (Parts.powerQ x k) := by
  induction k with
  | zero => exact intFr (one _)
  | succ k ih =>
    rw [Parts.powerQ,Nat.mul_succ,← add_assoc]
    exact ih.mul hx

theorem sumFr {g : ℕ → Fraction} (h : ∀ i < n, Fr e (g i)) :
    Fr ((e+1)*n) (Parts.sumQ g n) := by
  induction n with
  | zero => exact intFr (zero _)
  | succ n ih =>
    rw [Parts.sumQ,Nat.mul_succ,← add_assoc]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))
