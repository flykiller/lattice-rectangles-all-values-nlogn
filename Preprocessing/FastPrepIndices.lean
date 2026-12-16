import FastPrepPlan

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
variable {e : Codec γ} {A : α → Array γ}

namespace Plan
variable (h : X.Plan n e A)
include h


theorem canTest : X.CanTest (countOf A) (X.rows n e A) := by
  apply World.Codec.testLt _ (h.testView.number h.size)
  apply readAt (h.testView.number h.start) (h.testView.number h.size)
    (fun y ↦ Nat.le_of_lt_succ y.2.isLt)
  · exact fun _ hy ↦ h.address _ ⟨hy.large,hy.room⟩
  · exact fun _ _ ↦ Image.arrayIndex ..

theorem rowNumber : Num (X.partialRows n e A).world.env (fun y ↦ y.2.val) := by
  apply readAt (h.rowView.number h.start) (h.rowView.number h.size) (fun y ↦ y.2.isLt.le)
  · exact fun _ hy ↦ h.address _ ⟨hy.large,hy.room⟩
  · exact fun _ _ ↦ Image.arrayIndex ..

theorem lastNumber : Num (X.newItem n e A).world.env (fun y ↦ y.2.val) := by
  apply readAt (h.lastView.number h.start) (h.lastView.number h.size) (fun y ↦ y.2.isLt.le)
  · exact fun _ hy ↦ h.address _ ⟨hy.large,hy.room⟩
  · exact fun _ _ ↦ Image.addedIndex ..

theorem itemNumber :
    Num ((X.newLink n e A).before (position n e A)).env (fun y ↦ y.2.val) := by
  have v := valueView (X := X) (n := n) (e := e) (A := A)
  apply beforeIndex (v.number h.start) (v.number h.size) (fun y ↦ y.2.isLt.le)
  · intro y hy
    refine ⟨h.low _ ⟨hy.large,hy.room⟩,?_⟩
    unfold position
    omega
  · intro y _
    simp only [newLink,change,Image.linked]
    rw [Function.update_of_ne (by omega : n y.1 ≠ n y.1+1+y.2),Image.arrayIndex]

theorem bump :
    (X.newItem n e A).Builds (nextImage (countOf A) (X.rows n e A)) (fun _ ↦ 1) := by
  have hs : (X.newItem n e A).Address (fun y ↦ n y.1) :=
    fun _ hy ↦ h.address _ ⟨hy.large,hy.room⟩
  apply (write hs (h.lastView.number h.start) (h.lastNumber.add (Num.const 1)).val).eq
  intro y _ i _ _
  exact congrFun (Image.arrayStep _ _ _ y.2) i

end Plan
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
