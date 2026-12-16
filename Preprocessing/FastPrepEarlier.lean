import FastPrepPrevious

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


def Short (X : Frame α) (e : Codec γ) (A : α → Array γ) :=
  ∃ D, ∀ x, 2^32 ≤ X.N x → (e.contents (A x)).length ≤ 2^(D*precision (X.N x))

namespace Plan
variable {q : β → Item A} {idx : β → ℕ}

theorem previousLink (h : X.Plan n e A) (hs : X.Short e A)
    (hj : ∀ y, idx y < (q y).2.val)
    (hi : Num ((X.partialRows n e A).world.pull q).env idx) :
    Num ((X.partialRows n e A).world.pull q).env
      (fun y ↦ e.offset (A (q y).1) (idx y)) := by
  have hn := (World.pullNum (h.rowView.number h.start) q).add (Num.const 1)
  apply World.Field.num _ (hn.add hi)
  obtain ⟨D,d⟩ := hs
  refine ⟨⟨D,?_⟩,?_⟩
  · intro y hy
    have hu := offsetFits e (A (q y).1) ⟨idx y,(hj y).trans (q y).2.isLt⟩
    exact TransferWidth.smallNat ((Nat.le_add_right _ _).trans (hu.trans (d _ hy)))
  · intro y m w M hx
    obtain ⟨hb,rfl,hm⟩ := hx
    have ht := h.linkRoom (q y) ⟨hb.large,hb.room⟩
    have hl := h.low (q y).1 ⟨hb.large,hb.room⟩
    have hh := hj y
    have hv : n (q y).1+1+idx y < X.space (q y).1 := by omega
    refine ⟨hv,?_⟩
    have he := hm.data _ (hl.trans (show n (q y).1 ≤ n (q y).1+1+idx y by omega)) hv
    exact he.trans (congrArg (fun z : ℤ ↦ (z : Word w))
      (Image.oldOffset _ _ _ hh (q y).2.isLt.le))

end Plan
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
