import FastPrepEmitArray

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

variable {δ : Type} {d : Codec δ} {a' : α → γ} {b' : α → δ} {deflt : γ}

theorem restrictBefore {C : α → Prop} (X : Frame α) (n : α → ℕ) :
    Extends ((X.pull (Subtype.val (p := C))).before (fun y ↦ n y.val)) (X.before n)
      Subtype.val :=
  advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ rfl)

theorem Emits.cases {b : α → Prop} [∀ x, Decidable (b x)]
    (hb : Z W.env (fun x ↦ if b x then 1 else 0))
    (yes : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
      (∀ y, b (q y)) → Emits U (fun y ↦ xs (q y)) (fun y ↦ t (q y)))
    (no : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
      (∀ y, ¬b (q y)) → Emits U (fun y ↦ xs (q y)) (fun y ↦ t (q y))) :
    Emits W xs (fun x ↦ t x+1) := by
  constructor
  intro β Y q p v l bd
  apply branch (b := fun y ↦ b (q y)) (t := fun y ↦ t (q y)) (l.full.scalar (v.scalar hb))
  · have hu := restrictBefore (C := fun y ↦ b (q y)) Y p
    exact (yes (hu.trans v) (fun y ↦ y.property)).save (l.pull _) (bd.move hu.size)
  · have hu := restrictBefore (C := fun y ↦ ¬b (q y)) Y p
    exact (no (hu.trans v) (fun y ↦ y.property)).save (l.pull _) (bd.move hu.size)

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
