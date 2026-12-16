import FastPrepPreviousView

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
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

theorem pullBefore (X : Frame α) (n : α → ℕ) (q : β → α) :
    Extends ((X.pull q).before (fun y ↦ n (q y))) ((X.before n).pull q) id := by
  have v : Extends ((X.pull q).before (fun y ↦ n (q y))) (X.before n) q :=
    advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ rfl)
  exact ⟨v.size,fun a ↦ v.use a⟩

theorem Extends.pull (h : Extends U W q) {δ : Type} (f : δ → β) :
    Extends (U.pull f) W (fun y ↦ q (f y)) :=
  ⟨fun y ↦ h.size (f y),fun a ↦ h.use a⟩

theorem Saves.cases {b : α → Prop} [∀ x, Decidable (b x)]
    (l : X.Located n (fun x ↦ (xs x).length))
    (h : Z (X.before n).env (fun x ↦ if b x then 1 else 0))
    (yes : Writer ((X.before n).pull (Subtype.val (p := b)))
      (fun y ↦ xs y.val) (fun y ↦ t y.val))
    (no : Writer ((X.before n).pull (Subtype.val (p := fun x ↦ ¬b x)))
      (fun y ↦ xs y.val) (fun y ↦ t y.val)) :
    X.Saves n xs (fun x ↦ t x+1) := by
  apply branch (b := b) (t := t) (l.full.scalar h)
  · exact yes.put (X.pullBefore n _) (l.pull _)
  · exact no.put (X.pullBefore n _) (l.pull _)
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
