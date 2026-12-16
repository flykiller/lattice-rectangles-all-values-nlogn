import FastPrepBufferImage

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

namespace Buffer
variable {zs : α → List ℤ} {b : α → ℕ} {l : ℕ}

abbrev Room (X : Frame α) (n : α → ℕ) (k : ℕ) := X.Located n (fun _ ↦ k)

def part (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) (i : ℕ) :=
  (X.after n xs).before (fun x ↦ n x+i)

theorem prior (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) (i : ℕ) :
    Extends (part X n xs i) (X.before n) id := by
  refine advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ Nat.le_add_right _ _) ?_
  exact fun _ _ _ hi ↦ Image.outside _ _ _ (.inl hi)

variable (h : Room X n k)
include h

theorem Room.space (xs : α → List ℤ) (hi : i+j ≤ k) :
    Room (X.after n xs) (fun x ↦ n x+i) j := by
  refine ⟨fun x hx ↦ (h.low x ⟨hx.large,hx.room⟩).trans (Nat.le_add_right _ _),?_,
    (prior X n xs i).number (h.start.add (Num.const i))⟩
  intro x hx
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left hi _).trans (h.high x ⟨hx.large,hx.room⟩)

theorem Room.beforeNumber (hj : j < i) (hf : (X.before n).Narrow (fun x ↦ (b x : ℤ)))
    (he : ∀ x, (xs x)[j]? = some (b x : ℤ)) :
    Num (part X n xs i).env b := by
  apply World.Field.num _ ((prior X n xs i).number (h.start.add (Num.const j)))
  apply beforeField ((prior X n xs i).narrow hf)
  · intro x hx
    exact ⟨(h.low x ⟨hx.large,hx.room⟩).trans (Nat.le_add_right _ _),Nat.add_lt_add_left hj _⟩
  · exact fun x _ ↦ Image.inside (he x) _ _

theorem Room.number (hj : j < k) (hf : (X.before n).Narrow (fun x ↦ (b x : ℤ)))
    (he : ∀ x, (xs x)[j]? = some (b x : ℤ)) :
    Num (X.after n xs).world.env b :=
  (h.space xs (i := k) (j := 0) le_rfl).full.number (h.beforeNumber hj hf he)

theorem Room.edit (hi : i < k) (hf : Z (X.after n xs).world.env f)
    (he : ∀ x, Function.update ((X.data x).fill (n x) (xs x)) (n x+i) (f x) =
      (X.data x).fill (n x) (ys x)) :
    (X.after n xs).Builds (X.filled n ys) (fun _ ↦ 1) := by
  have l := h.space xs (i := i) (j := 1) hi
  apply (write (l.address (fun _ ↦ by decide)) (l.full.number l.start) hf).eq
  intro x _ j _ _
  exact congrFun (he x) j

end Buffer
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
