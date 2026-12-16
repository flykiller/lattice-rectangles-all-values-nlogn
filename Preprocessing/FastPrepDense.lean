import FastPrepArray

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


/-- Width is a word count and can be zero. No positivity is needed. -/
def FixedWidth (e : Codec γ) (k : ℕ) := ∀ v, (e.pack v).length = k

namespace FixedWidth

theorem offset (h : FixedWidth e k) (B : Array γ) (hi : i ≤ B.size) :
    e.offset B i = i*k := by
  induction i with
  | zero => simp [Codec.offset]
  | succ i ih =>
    rw [Image.offsetNext e (Nat.lt_of_succ_le hi),ih (by omega),h,Nat.succ_mul]

theorem length (h : FixedWidth e k) (B : Array γ) :
    (e.arrayWords B).length = B.size + B.size*k + 1 := by
  rw [Codec.arrayLength,← Image.offsetEnd,h.offset B le_rfl]

theorem links (h : FixedWidth e k) (p : X.Plan n e A) : X.Links n e A :=
  (p.rowNumber.mul (Num.const k)).eq (fun y ↦ (h.offset _ y.2.isLt.le).symm)

theorem signed : FixedWidth Codec.signed 1 := fun _ ↦ rfl
theorem unsigned : FixedWidth Codec.unsigned 1 := fun _ ↦ rfl
theorem flag : FixedWidth Codec.flag 1 := fun _ ↦ rfl
theorem vec : FixedWidth Codec.vec 2 := fun _ ↦ rfl

theorem pair {δ : Type} {d : Codec δ} (h : FixedWidth e k) (g : FixedWidth d j) :
    FixedWidth (e.pair d) (k+j+1) := by
  intro v
  rw [Codec.pairLength,h,g]

theorem via {δ : Type} (h : FixedWidth e k) (f : δ → γ) :
    FixedWidth (e.via f) k := fun x ↦ h (f x)

theorem array (h : FixedWidth e k) (p : X.Plan n e A)
    (step : (X.newLink n e A).Saves (position n e A) (fun y ↦ e.pack (item A y))
      (fun _ ↦ j)) :
    X.Saves n (fun x ↦ e.arrayWords (A x)) (fun x ↦ (j+3)*(A x).size+1) := by
  apply p.array (cost := fun _ _ ↦ j) (uses := fun _ i ↦ (j+3)*i) (h.links p) step
  intro x _ i _
  rw [Nat.mul_succ,Nat.add_comm]

end FixedWidth
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
