import FastLedgerNext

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

namespace Site
variable (h : Site X n xs)
include h

theorem advance (hd : Num (X.before n).env size) (hi : ∀ x, idx x ≤ size x)
    (he : ∀ x, (xs x).length = (ys x).length)
    (hu : Limited (X.before n) ys)
    (step : Emits (reading X n idx xs) ys t) :
    (now X n idx xs).Builds (now X n (fun x ↦ idx x+1) ys).data
      (fun x ↦ t x+(2*(ys x).length+2)+1) := by
  have hw : (now X n idx xs).Saves (tailAt n xs) ys t := by
    exact step.put (q:=id) ⟨fun _ => rfl,fun a => a⟩ (h.nextSlot idx he) hu
  exact ((Frame.Builds.seq hw (h.mirror idx he hu).save).seq (h.inc hd hi he))

theorem test (hd : Num (X.before n).env size) (hi : ∀ x, idx x ≤ size x) :
    Z (now X n idx xs).world.env (fun x ↦ if idx x < size x then 1 else 0) := by
  have v := (h.nextSlot idx (ys:=xs) (fun _ => rfl)).full
  exact Codec.testLt (v.number (h.clockNum hd hi)) (v.number ((before X n xs idx).number hd))

end Site

variable {F : Codec γ} {A : α → ℕ → γ} {D : α → ℕ → ℕ}

/-- A fixed-length state updated in two buffers. Each iteration may use the
    index, all earlier tapes, and the complete previous state. -/
structure Plan (W : World α) (F : Codec γ) (size : α → ℕ) (A : α → ℕ → γ)
    (D : α → ℕ → ℕ) : Prop where
  count : Num W.env size
  width : Num W.env (fun x ↦ (F.pack (A x 0)).length)
  same : ∀ x i, i ≤ size x → (F.pack (A x i)).length = (F.pack (A x 0)).length
  small : ∃ c, ∀ x, 2^32 ≤ W.N x → ∀ i ≤ size x,
    Enclosed (2^(c*precision (W.N x))) (F.pack (A x i))
  move : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    Num U.env i → (∀ y, i y < size (q y)) → Packed U F (fun y ↦ A (q y) (i y)) →
      Emits U (fun y ↦ F.pack (A (q y) (i y+1))) (fun y ↦ D (q y) (i y))

theorem Plan.extend (h : Plan W F size A D) (v : Extends U W q) :
    Plan U F (fun y ↦ size (q y)) (fun y ↦ A (q y)) (fun y ↦ D (q y)) := by
  obtain ⟨c,hc⟩ := h.small
  refine ⟨v.number h.count,v.number h.width,fun y ↦ h.same (q y),
    ⟨c,fun y hy i hi => ?_⟩,fun w => h.move (w.trans v)⟩
  rw [v.size] at hy ⊢
  exact hc _ hy _ hi

end Layers
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
