import FastPrepRotation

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

/-- A writer takes its inputs from the prefix of memory. It works at every free
    address after that prefix, including inside the body of an array loop. -/
structure Writer (W : World α) (xs : α → List ℤ) (t : α → ℕ) : Prop where
  length : Num W.env (fun x ↦ (xs x).length)
  put : ∀ {β : Type} {Y : Frame β} {q : β → α} {p : β → ℕ},
    Extends (Y.before p) W q → Y.Located p (fun y ↦ (xs (q y)).length) →
    Y.Saves p (fun y ↦ xs (q y)) (fun y ↦ t (q y))

theorem Writer.save (h : Writer (X.before n) xs t)
    (l : X.Located n (fun x ↦ (xs x).length)) : X.Saves n xs t :=
  h.put (q := id) ⟨fun _ ↦ rfl,fun a ↦ a⟩ l

theorem Writer.extend (h : Writer W xs t) (v : Extends U W q) :
    Writer U (fun y ↦ xs (q y)) (fun y ↦ t (q y)) :=
  ⟨v.number h.length,fun e l ↦ h.put (e.trans v) l⟩

theorem Writer.eq (h : Writer W xs t) (he : ∀ x, xs x = ys x) :
    Writer W ys t := (funext he) ▸ h

theorem Writer.bound (h : Writer W xs t) (he : ∀ x, 2^32 ≤ W.N x → t x ≤ r x) :
    Writer W xs r := by
  refine ⟨h.length,?_⟩
  intro β Y q p v l
  exact Builds.bound (h.put v l) (fun y hy ↦ he _ (by rw [← v.size]; exact hy.large))

theorem Fields.writer (h : Fields W xs) : Writer W xs (fun _ ↦ 1) := by
  obtain ⟨k,g⟩ := h.length
  exact ⟨(Num.const k).eq (fun x ↦ (g x).symm),fun v l ↦ (h.transport v).save l⟩

theorem Values.writer (h : Values W xs) : Writer W xs (fun x ↦ precision (W.N x)) := by
  obtain ⟨k,g⟩ := h.length
  refine ⟨(Num.const k).eq (fun x ↦ (g x).symm),?_⟩
  intro β Y q p v l
  exact Builds.bound ((h.transport v).save l) (fun y _ ↦ le_of_eq (congrArg precision (v.size y)))

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
