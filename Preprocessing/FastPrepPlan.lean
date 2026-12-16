import FastPrepRows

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


theorem room (x : α) (hx : X.Sound x) :
    n x + 1 + (A x).size + (e.contents (A x)).length ≤ X.space x := by
  have ht := h.high x hx
  rw [Codec.arrayLength] at ht
  omega

theorem address : X.Address n := h.toLocated.address (by intro x; rw [Codec.arrayLength]; omega)

theorem prior {q : β → α} {Y' : Frame β} (hs : ∀ y, Y'.N y = X.N (q y))
    (hm : ∀ y, Y'.space y = X.space (q y))
    (hu : ∀ y, ∀ i, i < n (q y) → Y'.data y i = X.data (q y) i) :
    Extends Y'.world (X.before n) q := by
  refine ⟨hs,?_⟩
  intro w m M y he
  obtain ⟨hy,rfl,hM⟩ := he
  have hx : X.Sound (q y) :=
    ⟨by rw [← hs]; exact hy.large,by rw [← hs,← hm]; exact hy.room⟩
  have hl := (h.address _ hx).2.le
  rw [← hm] at hl
  refine ⟨hx,hm y,hl,by rw [← hs]; exact hM.input,?_⟩
  intro i hi ht
  rw [← hs] at hi
  rw [hM.data _ hi (ht.trans_le hl),hu y i ht]

theorem testView :
    Extends (X.guards (countOf A) (X.rows n e A)).world (X.before n) Sigma.fst :=
  h.prior (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ hi ↦ X.rowsKeep _ _ _ _ _ hi)

theorem rowView : Extends (X.partialRows n e A).world (X.before n) Sigma.fst :=
  h.prior (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ hi ↦ X.rowsKeep _ _ _ _ _ hi)

theorem lastView : Extends (X.newItem n e A).world (X.before n) Sigma.fst :=
  h.prior (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ hi ↦ X.newItemKeep _ _ _ _ hi)

omit h in
theorem valueView :
    Extends ((X.newLink n e A).before (position n e A)) (X.before n) Sigma.fst := by
  refine advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
    (fun y _ _ hi ↦ X.newLinkKeep _ _ _ _ hi)
  intro y _
  unfold position
  omega

end Plan
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
