import FastPrepGrid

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


/-- A fixed list of computed fields. The values vary, the number of fields does not. -/
inductive Fields (W : World α) : (α → List ℤ) → Prop where
  | nil : Fields W (fun _ ↦ [])
  | cons {f : α → ℤ} {xs : α → List ℤ} (head : Z W.env f) (tail : Fields W xs) :
      Fields W (fun x ↦ f x :: xs x)

namespace Fields

theorem single (h : Z W.env f) : Fields W (fun x ↦ [f x]) := .cons h .nil

theorem length (h : Fields W xs) : ∃ k, ∀ x, (xs x).length = k := by
  induction h with
  | nil => exact ⟨0,fun _ ↦ rfl⟩
  | cons _ _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,fun x ↦ by rw [List.length_cons,hk]⟩

theorem append (h : Fields W xs) (t : Fields W ys) :
    Fields W (fun x ↦ xs x ++ ys x) := by
  induction h with
  | nil => exact t
  | cons g _ ih => exact .cons g ih

theorem join (h : Fields W xs) (t : Fields W ys) :
    Fields W (fun x ↦ World.join (xs x) (ys x)) := by
  obtain ⟨k,hk⟩ := h.length
  exact .cons ((Num.const k).eq (fun x ↦ (hk x).symm)).val (h.append t)

theorem transport (h : Fields W xs) (d : Extends U W q) :
    Fields U (fun y ↦ xs (q y)) := by
  induction h with
  | nil => exact .nil
  | cons g _ ih => exact .cons (d.scalar g) ih

theorem via (h : Fields W xs) (he : ∀ x, xs x = ys x) : Fields W ys := (funext he) ▸ h

theorem both {δ : Type} {d e : Codec δ} {v : α → δ}
    (h : Fields W (fun x ↦ d.pack (v x))) (t : Fields W (fun x ↦ e.pack (v x))) :
    Fields W (fun x ↦ (d.both e).pack (v x)) := h.join t

theorem vector {z : α → VecZ} (h : V W.env z) :
    Fields W (fun x ↦ Codec.vec.pack (z x)) := .cons h.re (single h.im)

end Fields
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
