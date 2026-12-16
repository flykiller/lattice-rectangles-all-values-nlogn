import FastPrepEarlier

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
variable {e : Codec γ} {B : α → Array (Array γ)} {deflt : γ}
variable {q : β → Item B} {idx : β → ℕ}

namespace Plan

theorem rowFits (e : Codec γ) (deflt : γ) (A : Array (Array γ)) (i : Fin A.size) :
    (e.array deflt).offset A i + A[i.val].size + 1 ≤ ((e.array deflt).contents A).length := by
  have hh := offsetFits (e.array deflt) A i
  change _ + (e.arrayWords A[i.val]).length ≤ _ at hh
  rw [Codec.arrayLength] at hh
  omega

theorem previousSize (h : X.Plan n (e.array deflt) B) (hs : X.Short (e.array deflt) B)
    (hj : ∀ y, idx y < (q y).2.val) (hk : ∀ y, (q y).2.val = idx y+1)
    (hi : Num ((X.partialRows n (e.array deflt) B).world.pull q).env idx) :
    Num ((X.partialRows n (e.array deflt) B).world.pull q).env
      (fun y ↦ ((B (q y).1)[idx y]'((hj y).trans (q y).2.isLt)).size) := by
  have hn := (World.pullNum (h.rowView.number h.start) q).add (Num.const 1)
  have hc := World.pullNum (h.rowView.number h.size) q
  apply World.Field.num _ ((hn.add hc).add (h.previousLink hs hj hi))
  obtain ⟨D,d⟩ := hs
  refine ⟨⟨D,?_⟩,?_⟩
  · intro y hy
    have hu := rowFits e deflt (B (q y).1) ⟨idx y,(hj y).trans (q y).2.isLt⟩
    apply TransferWidth.smallNat
    apply le_trans _ (hu.trans (d _ hy))
    exact (Nat.le_add_left _ _).trans (Nat.le_succ _)
  · intro y m w M hx
    obtain ⟨hb,rfl,hm⟩ := hx
    have ht := h.room (q y).1 ⟨hb.large,hb.room⟩
    have hl := h.low (q y).1 ⟨hb.large,hb.room⟩
    have hu := rowFits e deflt (B (q y).1) ⟨idx y,(hj y).trans (q y).2.isLt⟩
    dsimp only at hu
    let pos := n (q y).1+1+(B (q y).1).size+(e.array deflt).offset (B (q y).1) (idx y)
    have hv : pos < X.space (q y).1 := by unfold pos; omega
    refine ⟨hv,?_⟩
    have he := hm.data pos (hl.trans (by unfold pos; omega)) hv
    apply he.trans
    apply congrArg (fun z : ℤ ↦ (z : Word w))
    change (X.data (q y).1).arrayState _ _ _ (q y).2.val _ = _
    conv => lhs; rw [hk y]
    exact Image.oldSize _ _ _ _ ((hj y).trans (q y).2.isLt)

end Plan
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
