import FastPrepIndices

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


def Links (X : Frame α) (n : α → ℕ) (e : Codec γ) (A : α → Array γ) :=
  Num (X.partialRows n e A).world.env (fun y ↦ e.offset (A y.1) y.2)

namespace Plan
variable (h : X.Plan n e A)
include h

theorem linkRoom (y : Item A) (hy : X.Sound y.1) :
    base (X.N y.1) ≤ n y.1+1+y.2 ∧ n y.1+1+y.2 < X.space y.1 := by
  have ht := h.room _ hy
  have hl := h.low _ hy
  have hi : y.2.val < (A y.1).size := y.2.isLt
  omega

theorem link (ho : X.Links n e A) :
    (X.partialRows n e A).Builds (X.newLink n e A).data (fun _ ↦ 1) := by
  have hs : (X.partialRows n e A).Address (fun y ↦ n y.1+1+y.2) :=
    fun y hy ↦ h.linkRoom y ⟨hy.large,hy.room⟩
  exact write hs (((h.rowView.number h.start).add (Num.const 1)).add h.rowNumber) ho.val

theorem itemLink (ho : X.Links n e A) :
    Num ((X.newLink n e A).before (position n e A)).env
      (fun y ↦ e.offset (A y.1) y.2) := by
  have v := valueView (X := X) (n := n) (e := e) (A := A)
  have hn := ((v.number h.start).add (Num.const 1)).add h.itemNumber
  apply World.Field.num _ hn
  refine beforeField (World.realize ho.val).narrow ?_ (fun _ _ ↦ Function.update_self _ _ _)
  intro y hy
  refine ⟨(h.linkRoom y ⟨hy.large,hy.room⟩).1,?_⟩
  have hi : y.2.val < (A y.1).size := y.2.isLt
  show n y.1+1+y.2.val < n y.1+1+(A y.1).size+e.offset (A y.1) y.2
  omega

theorem itemStart (ho : X.Links n e A) :
    Num ((X.newLink n e A).before (position n e A)).env (position n e A) := by
  have v := valueView (X := X) (n := n) (e := e) (A := A)
  exact (((v.number h.start).add (Num.const 1)).add (v.number h.size)).add (h.itemLink ho)

end Plan
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
