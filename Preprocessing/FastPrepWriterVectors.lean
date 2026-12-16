import FastPrepWriterArray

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
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

theorem Writer.vectors {A : ℕ → Array VecZ} (h : Num W.env (fun x ↦ (A (W.N x)).size))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < (A (U.N y)).size) →
      V (SeriesWork.env U) (fun y ↦ (A (U.N y)).getD (i y) 0)) :
    Writer W (fun x ↦ Codec.vecList.pack (A (W.N x)))
      (fun x ↦ (precision (W.N x)+3)*(A (W.N x)).size+1) := by
  apply Writer.each (deflt := 0) (t := fun x ↦ precision (W.N x))
    (A := fun x ↦ A (W.N x)) FixedWidth.vec h
  intro β U q i v hi hl
  have ht := step v hi (fun y ↦ by rw [v.size]; exact hl y)
  refine ((Values.vector ht).writer.eq ?_).bound ?_
  · intro y
    rw [v.size]
  · intro y _
    rw [v.size]

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
