import FastPrepIndex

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

namespace Frame
variable {d : α → ℕ} {S : α → ℕ → Image} {cost uses : α → ℕ → ℕ}
  {guard body : Fragment} {L R C D : ℕ}

/-- `S` records the contents outside the counter. The body may depend
    on the current counter. Only the increment changes the counter itself. -/
theorem counted (hj : j < 2^31) (h0 : ∀ x, S x 0 = X.data x)
    (test : Num (X.guards d (X.indexed j S)).world.env (fun y ↦ d y.1))
    (endTest : Num (X.afterStep j d S).world.env (fun y ↦ d y.1))
    (step : (X.running j d S).Builds (X.afterStep j d S).data (prices d cost))
    (he : ∀ x, X.Sound x → ∀ i < d x, cost x i + 2 + uses x i ≤ uses x (i+1)) :
    X.Builds (fun x ↦ X.indexed j S x (d x)) (fun x ↦ uses x (d x)+1) := by
  let Y := X.change (X.putAt (X.slot j) (fun _ ↦ 0))
  apply (setSlot (X := X) hj (Z.const 0)).compose (t := fun _ ↦ 1)
    (r := fun x ↦ uses x (d x)+1) _ (fun _ _ ↦ Nat.succ_pos _) (fun _ _ ↦ le_rfl)
  apply loop (X := Y) (S := X.indexed j S) (d := d) (cost := fun x i ↦ cost x i + 1)
    (uses := uses) _ (counterTest hj test)
  · exact step.seq (counterNext hj endTest)
  · exact fun x hx ↦ he x ⟨hx.large,hx.room⟩
  · intro x
    simp only [Y,change,putAt,indexed,h0,Nat.cast_zero]

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
