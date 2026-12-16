import FastPrepLiftCells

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
variable {q : β → Item A} {idx : β → ℕ}

theorem linkedOffset (h : X.Plan n e A) (hs : X.Short e A)
    (hj : ∀ y, idx y < (q y).2.val)
    (hi : Num ((X.ItemWorld n e A).pull q).env idx) :
    Num ((X.ItemWorld n e A).pull q).env
      (fun y ↦ e.offset (A (q y).1) (idx y)) := by
  have v := Plan.valueView (X := X) (n := n) (e := e) (A := A)
  have hn := (World.pullNum (v.number h.start) q).add (Num.const 1)
  apply World.Field.num _ (hn.add hi)
  obtain ⟨D,d⟩ := hs
  refine ⟨⟨D,?_⟩,?_⟩
  · intro y hy
    have hu := offsetFits e (A (q y).1) ⟨idx y,(hj y).trans (q y).2.isLt⟩
    exact TransferWidth.smallNat ((Nat.le_add_right _ _).trans (hu.trans (d _ hy)))
  · intro y m w M hx
    obtain ⟨hb,rfl,ht,_,hm⟩ := hx
    have hl := h.low (q y).1 ⟨hb.large,hb.room⟩
    have hh := hj y
    have hk : (q y).2.val < (A (q y).1).size := (q y).2.isLt
    have hu : n (q y).1+1+idx y < position n e A (q y) := by unfold position; omega
    refine ⟨hu.trans_le ht,?_⟩
    have he := hm _ (hl.trans (show n (q y).1 ≤ n (q y).1+1+idx y by omega)) hu
    apply he.trans
    apply congrArg (fun z : ℤ ↦ (z : Word w))
    change (X.data (q y).1).linked _ _ _ (q y).2.val _ = _
    rw [Image.linked,Function.update_of_ne (by omega)]
    exact Image.oldOffset _ _ _ hh hk.le

end Plan
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
