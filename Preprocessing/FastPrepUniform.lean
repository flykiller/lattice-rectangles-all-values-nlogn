import FastPrepPointProgram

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

def UniformWidth (e : Codec γ) (A : Array γ) (k : ℕ) :=
  ∀ i, (hi : i < A.size) → (e.pack (A[i]'hi)).length = k

namespace UniformWidth
variable {B : Array γ}

theorem offset (h : UniformWidth e B k) (hi : i ≤ B.size) :
    e.offset B i = i*k := by
  induction i with
  | zero => simp [Codec.offset]
  | succ i ih =>
    rw [Image.offsetNext e (Nat.lt_of_succ_le hi),ih (by omega),h,Nat.succ_mul]

theorem length (h : UniformWidth e B k) :
    (e.arrayWords B).length = B.size + B.size*k + 1 := by
  rw [Codec.arrayLength,← Image.offsetEnd,h.offset le_rfl]

theorem fixed (h : FixedWidth e k) (B : Array γ) : UniformWidth e B k :=
  fun _ _ ↦ h _

theorem ofFn {f : Fin i → γ} (h : ∀ j, (e.pack (f j)).length = k) :
    UniformWidth e (Array.ofFn f) k := by
  intro t ht
  rw [Array.getElem_ofFn]
  exact h _

theorem links (h : ∀ x, UniformWidth e (A x) (r x)) (pl : X.Plan n e A)
    (hr : Num (X.before n).env r) : X.Links n e A :=
  (pl.rowNumber.mul (pl.rowView.number hr)).eq
    (fun y ↦ ((h _).offset y.2.isLt.le).symm)

end UniformWidth
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
