import FastPrepBufferRoom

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

variable (h : Room X n k)
include h

theorem Room.tail (hi : i+j ≤ k) (hx : ∀ x, (xs x).length = i) (hy : ∀ x, (ys x).length = j)
    (hz : ∀ x, (zs x).length = j)
    (g : Writer (part X n (fun x ↦ xs x ++ ys x) i) zs t) :
    (X.after n (fun x ↦ xs x ++ ys x)).Builds (X.filled n (fun x ↦ xs x ++ zs x)) t := by
  have l := h.space (fun x ↦ xs x ++ ys x) hi
  have hh : (fun x ↦ (zs x).length) = fun _ ↦ j := funext hz
  apply Builds.eq (g.save (hh.symm ▸ l))
  intro x _ a _ _
  change Image.fill ((X.data x).fill (n x) (xs x ++ ys x)) (n x+i) (zs x) a = _
  rw [← hx x,overwriteAfter _ _ _ _ _ ((hy x).trans (hz x).symm)]
  rfl

theorem Room.first (hi : 0 < k) (hf : Z (X.after n (fun x ↦ g x :: xs x)).world.env f) :
    (X.after n (fun x ↦ g x :: xs x)).Builds (X.filled n (fun x ↦ f x :: xs x))
      (fun _ ↦ 1) :=
  h.edit hi hf (fun _ ↦ replaceFirst ..)

theorem Room.second (hi : 1 < k) {z : α → ℤ}
    (hf : Z (X.after n (fun x ↦ z x :: g x :: xs x)).world.env f) :
    (X.after n (fun x ↦ z x :: g x :: xs x)).Builds
      (X.filled n (fun x ↦ z x :: f x :: xs x)) (fun _ ↦ 1) := by
  apply h.edit hi hf
  intro x
  rw [Image.fill,replaceFirst]
  rfl

theorem Room.third (hi : 2 < k) {z z' : α → ℤ}
    (hf : Z (X.after n (fun x ↦ z x :: z' x :: g x :: xs x)).world.env f) :
    (X.after n (fun x ↦ z x :: z' x :: g x :: xs x)).Builds
      (X.filled n (fun x ↦ z x :: z' x :: f x :: xs x)) (fun _ ↦ 1) := by
  apply h.edit hi hf
  intro x
  rw [Image.fill,Image.fill,replaceFirst]
  rfl

end Buffer
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
