import FastPrepLink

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


theorem offsetFits (e : Codec γ) (B : Array γ) (i : Fin B.size) :
    e.offset B i + (e.pack B[i.val]).length ≤ (e.contents B).length := by
  rw [← Image.offsetNext e i.isLt,Codec.offset,Codec.contents]
  conv => rhs; rw [← List.take_append_drop (i.val+1) B.toList,List.flatMap_append,
    List.length_append]
  exact Nat.le_add_right _ _

namespace Plan
variable (h : X.Plan n e A)
include h

theorem locatedItem (ho : X.Links n e A) :
    (X.newLink n e A).Located (position n e A) (fun y ↦ (e.pack (item A y)).length) := by
  refine ⟨?_,?_,h.itemStart ho⟩
  · intro y hy
    refine (h.low y.1 ⟨hy.large,hy.room⟩).trans ?_
    unfold position
    omega
  · intro y hy
    have hu := h.room y.1 ⟨hy.large,hy.room⟩
    rw [position,Nat.add_assoc]
    exact (Nat.add_le_add_left (offsetFits e (A y.1) y.2) _).trans hu

theorem writeRow {t : Item A → ℕ} (ho : X.Links n e A)
    (step : (X.newLink n e A).Saves (position n e A) (fun y ↦ e.pack (item A y)) t) :
    (X.partialRows n e A).Builds (nextImage (countOf A) (X.rows n e A))
      (fun y ↦ 1+t y+1) := by
  have ha : (X.newLink n e A).Builds (X.newItem n e A).data t := step
  exact ((h.link ho).seq ha).seq h.bump

theorem array {cost uses : α → ℕ → ℕ} (ho : X.Links n e A)
    (step : (X.newLink n e A).Saves (position n e A) (fun y ↦ e.pack (item A y))
      (prices (countOf A) cost))
    (he : ∀ x, X.Sound x → ∀ i < (A x).size, cost x i + 3 + uses x i ≤ uses x (i+1)) :
    X.Saves n (fun x ↦ e.arrayWords (A x)) (fun x ↦ uses x (A x).size+1) := by
  let Y := X.change (X.putAt n (fun _ ↦ 0))
  have start := write h.address (h.full.number h.start) (Z.const 0)
  have hc : Y.Builds (fun x ↦ X.rows n e A x (A x).size) (fun x ↦ uses x (A x).size+1) := by
    apply loop (X := Y) (S := X.rows n e A) (d := countOf A)
      (cost := fun x i ↦ 1+cost x i+1) (uses := uses) (fun _ ↦ rfl) h.canTest (h.writeRow ho step)
    intro x hx i hi
    have := he x ⟨hx.large,hx.room⟩ i hi
    omega
  apply Builds.eq (start.compose hc (fun _ _ ↦ Nat.succ_pos _) (fun _ _ ↦ le_rfl))
  intro x _ i _ _
  exact congrFun (Image.arrayEnd _ _ _ _) i

end Plan
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
