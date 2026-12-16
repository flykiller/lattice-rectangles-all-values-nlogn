import FastLedgerPatchChange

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
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

namespace Patch
variable {xs ys : α → List ℤ} {idx size loc : α → ℕ} {value : α → ℤ}
variable {F : Codec γ} {A : α → ℕ → γ} {J : α → ℕ → ℕ} {B : α → ℕ → ℤ}

/-- A loop that overwrites one word per step. The two leading words
    store the length of the counter field and the current iteration. -/
structure Plan (W : World α) (F : Codec γ) (size : α → ℕ) (A : α → ℕ → γ) : Prop where
  count : Num W.env size
  same : ∀ x i, i ≤ size x → (F.pack (A x i)).length = (F.pack (A x 0)).length
  small : ∃ c, ∀ x, 2^32 ≤ W.N x → ∀ i ≤ size x,
    Enclosed (2^(c*precision (W.N x))) (F.pack (A x i))
  move : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    Num U.env i → (∀ y, i y < size (q y)) → Packed U F (fun y ↦ A (q y) (i y)) →
      ∃ (j : β → ℕ) (z : β → ℤ), Num U.env j ∧ Z U.env z ∧ ∀ y,
        applied (F.pack (A (q y) (i y))) (F.pack (A (q y) (i y+1))) (j y) (z y)

def process (X : Frame α) (n : α → ℕ) (F : Codec γ) (A : α → ℕ → γ) (x : α) (i : ℕ) :=
  (X.data x).fill (n x) (words i (F.pack (A x i)))

def space (F : Codec γ) (A : α → ℕ → γ) (x : α) := (F.pack (A x 0)).length+2

theorem Plan.extend (h : Plan W F size A) (v : Extends U W q) :
    Plan U F (fun y ↦ size (q y)) (fun y ↦ A (q y)) := by
  obtain ⟨c,hc⟩ := h.small
  refine ⟨v.number h.count,fun y ↦ h.same (q y),⟨c,fun y hy i hi => ?_⟩,fun w => h.move (w.trans v)⟩
  rw [v.size] at hy ⊢
  exact hc _ hy _ hi

theorem Plan.edge (h : Plan (X.before n) F size A) (l : X.Located n (space F A))
    (hi : ∀ x, idx x ≤ size x) : Site X n (fun x ↦ F.pack (A x (idx x))) := by
  refine ⟨l.low,?_,l.start⟩
  intro x hx
  rw [h.same _ _ (hi x)]
  exact l.high x hx

theorem Plan.range (h : Plan W F size A) (hi : ∀ x, idx x ≤ size x) :
    Limited W (fun x ↦ F.pack (A x (idx x))) := by
  obtain ⟨c,hc⟩ := h.small
  exact ⟨c,fun x hx ↦ hc x hx _ (hi x)⟩

end Patch
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
