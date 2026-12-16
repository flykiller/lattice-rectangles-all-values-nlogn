import FastLedgerSwap

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Layers
variable {xs ys : α → List ℤ} {idx size : α → ℕ}

structure Site (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) : Prop where
  loc : Located X n (fun x ↦ 3+(xs x).length+(xs x).length)
  size : Num (X.before n).env (fun x ↦ (xs x).length)
  limited : Limited (X.before n) xs

def reading (X : Frame α) (n idx : α → ℕ) (xs : α → List ℤ) :=
  (now X n idx xs).before (tailAt n xs)

namespace Site
variable (h : Site X n xs)
include h

omit h in
theorem before (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) (idx : α → ℕ) : Extends (reading X n idx xs) (X.before n) id := by
  refine advanceTo (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro x _
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · intro x _ i hi
    exact prior _ _ _ _ _ hi

theorem clockNum (hd : Num (X.before n).env size) (hi : ∀ x, idx x ≤ size x) :
    Num (reading X n idx xs).env idx := by
  have v := before X n xs idx
  apply beforeIndex (p:=clock n)
    ((v.number h.loc.start).add (Num.const 1)) (v.number hd) hi
  · intro x hx
    have := h.loc.low x ⟨hx.large,hx.room⟩
    change base (X.N x) ≤ n x+1 ∧ n x+1 < n x+3+(xs x).length
    omega
  · intro x _
    exact cursor ..

theorem nextSlot (idx : α → ℕ) (he : ∀ x, (xs x).length = (ys x).length) :
    (now X n idx xs).Located (tailAt n xs) (fun x ↦ (ys x).length) := by
  have v := before X n xs idx
  refine ⟨?_,?_,((v.number h.loc.start).add (Num.const 3)).add (v.number h.size)⟩
  · intro x hx
    exact (h.loc.low x ⟨hx.large,hx.room⟩).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · intro x hx
    have := h.loc.high x ⟨hx.large,hx.room⟩
    change n x+3+(xs x).length+(ys x).length ≤ X.space x
    rw [← he x];omega

theorem span (idx : α → ℕ) :
    (reading X n idx xs).Span (fun x ↦ n x+3) xs := by
  refine ⟨((before X n xs idx).number h.loc.start).add (Num.const 3),h.limited.widths,?_⟩
  intro x m w M hx i z hz
  obtain ⟨hs,rfl,ht,_,hm⟩ := hx
  have hl := h.loc.low x ⟨hs.large,hs.room⟩
  have hu := (List.getElem?_eq_some_iff.mp hz).choose
  have hi : n x+3+i < tailAt n xs x := Nat.add_lt_add_left hu _
  exact ⟨hi.trans_le ht,(hm _ (hl.trans (by omega)) hi).trans (congrArg (fun z : ℤ ↦ (z:Word w))
    (old _ _ _ hz))⟩

end Site
end Layers
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
