import FastPrepOutput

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
inductive Values (W : World α) : (α → List ℤ) → Prop where
  | nil : Values W (fun _ ↦ [])
  | cons {f : α → ℤ} {xs : α → List ℤ} (head : Z (SeriesWork.env W) f) (tail : Values W xs) :
      Values W (fun x ↦ f x :: xs x)

namespace Values

theorem single (h : Z (SeriesWork.env W) f) : Values W (fun x ↦ [f x]) := .cons h .nil

theorem length (h : Values W xs) : ∃ k, ∀ x, (xs x).length = k := by
  induction h with
  | nil => exact ⟨0,fun _ ↦ rfl⟩
  | cons _ _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,fun x ↦ by rw [List.length_cons,hk]⟩

theorem append (h : Values W xs) (t : Values W ys) :
    Values W (fun x ↦ xs x ++ ys x) := by
  induction h with
  | nil => exact t
  | cons g _ ih => exact .cons g ih

theorem join (h : Values W xs) (t : Values W ys) :
    Values W (fun x ↦ World.join (xs x) (ys x)) := by
  obtain ⟨k,hk⟩ := h.length
  exact .cons ((Num.const k).eq (fun x ↦ (hk x).symm)).val (h.append t)

theorem transport (h : Values W xs) (d : Extends U W q) :
    Values U (fun y ↦ xs (q y)) := by
  induction h with
  | nil => exact .nil
  | cons g _ ih => exact .cons (SeriesWork.transport d g) ih

theorem via (h : Values W xs) (he : ∀ x, xs x = ys x) : Values W ys := (funext he) ▸ h

theorem both {δ : Type} {d e : Codec δ} {v : α → δ}
    (h : Values W (fun x ↦ d.pack (v x))) (t : Values W (fun x ↦ e.pack (v x))) :
    Values W (fun x ↦ (d.both e).pack (v x)) := h.join t

theorem vector {z : α → VecZ} (h : V (SeriesWork.env W) z) :
    Values W (fun x ↦ Codec.vec.pack (z x)) := .cons h.re (single h.im)

end Values

theorem Values.emit (h : Values W xs) (loc : X.Located n (fun x ↦ (xs x).length))
    (d : Extends (X.before n) W id) :
    X.Saves n xs (fun x ↦ precision (X.N x)) := by
  induction h generalizing X n with
  | nil => exact X.idle.bound (fun _ _ ↦ precisionPos _)
  | @cons f xs head tail ih =>
    let Y := X.after n (fun x ↦ [f x])
    let p := fun x ↦ n x+1
    have hu : Extends (Y.before p) (X.before n) id := X.writtenBefore n _
    have hl : Y.Located p (fun x ↦ (xs x).length) := by
      refine ⟨?_,?_,(hu.number loc.start).add (Num.const 1)⟩
      · exact fun x hx ↦ (loc.low x ⟨hx.large,hx.room⟩).trans (Nat.le_succ _)
      · intro x hx
        have := loc.high x ⟨hx.large,hx.room⟩
        rw [List.length_cons] at this
        show n x+1+(xs x).length ≤ X.space x
        omega
    have hs := writeSeries (loc.address (by intro x; exact Nat.succ_pos _))
      (loc.full.number loc.start) (SeriesWork.transport loc.full (SeriesWork.transport d head))
    exact hs.next (ih hl (hu.trans d))

theorem Values.save (h : Values (X.before n) xs)
    (loc : X.Located n (fun x ↦ (xs x).length)) : X.Saves n xs (fun x ↦ precision (X.N x)) :=
  h.emit loc ⟨fun _ ↦ rfl,fun x ↦ x⟩


theorem Fields.computed (h : Fields W xs) : Values W xs := by
  induction h with
  | nil => exact .nil
  | cons g _ ih => exact .cons (SeriesWork.scalar g) ih

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
