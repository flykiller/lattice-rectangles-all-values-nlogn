import FastPrepWeights

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace Weights
open Transfer (I NodesZ)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  Catalogue.makeLine Transfer.line Transfer.entry

variable {W : World α} {ι : Type} {E : α → ι → ℤ}
variable {rows : α → Transfer.Weights} {nodes : α → NodesZ} {b : α → ℕ}

theorem trim {u' : α → Series.Fraction} (ht : Shift E n) (h : F E u') :
    V E (fun x ↦ Transfer.roundAt (n x) (u' x)) := by
  have v := ((h.re.pow 2).add (h.im.pow 2)).mul (ht.val.pow 2)
  have f := (h.den.pow 2).lt v
  have r : V E (fun x ↦ Line.ZTransform.shrink (u' x).den
      ((u' x).re*2^n x,(u' x).im*2^n x)) :=
    ⟨(h.re.mul ht.val).round h.den,(h.im.mul ht.val).round h.den⟩
  apply (V.select f r (V.const 0)).eq
  intro x
  simp only [Transfer.roundAt,Transfer.smallAt,decide_eq_true_eq,Line.ZTransform.shrink]
  split <;> rename_i hh
  · rw [ite_eq_right (not_le_of_gt hh)]
  · rw [ite_eq_left (le_of_not_gt hh)]

theorem Row.compute {A : ℕ → Transfer.Weights}
    (h : Row E (fun x ↦ A (p x))) (hb : Shift E b) (ht : Shift E n)
    (hv : ∀ i, V E (fun x ↦ nodes x i)) :
    V E (fun x ↦ Transfer.compute A (b x) (n x) (nodes x) (p x)) :=
  trim ht (F.ratio (h.dot hv) hb.val h.den)

end Weights
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
