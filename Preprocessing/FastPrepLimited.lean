import FastPrepMeasureArray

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

def Limited (W : World α) (xs : α → List ℤ) : Prop :=
  ∃ D, ∀ x, 2^32 ≤ W.N x → Enclosed (2^(D*precision (W.N x))) (xs x)

namespace Limited

theorem ofFamily {f' : ℕ → γ} (h : BSize.Family e f') (W : World α) :
    Limited W (fun x ↦ e.pack (f' (W.N x))) := by
  obtain ⟨D,u⟩ := h.uniform
  exact ⟨D,fun x ↦ u _⟩

theorem move (h : Limited W xs) (eqN : ∀ y, U.N y = W.N (q y)) :
    Limited U (fun y ↦ xs (q y)) := by
  obtain ⟨D,d⟩ := h
  refine ⟨D,fun y hy ↦ ?_⟩
  rw [eqN] at hy ⊢
  exact d _ hy

theorem widths (h : Limited W xs) :
    ∃ D, ∀ x, 2^32 ≤ W.N x → ∀ z ∈ xs x, Width.Small (D*precision (W.N x)) z := by
  obtain ⟨D,d⟩ := h
  exact ⟨D,fun x hx ↦ (d x hx).width⟩

theorem part (h : Limited W xs) (hl : ∀ x, (ys x).length ≤ (xs x).length)
    (he : ∀ x z, z ∈ ys x → z ∈ xs x) : Limited W ys := by
  obtain ⟨D,d⟩ := h
  exact ⟨D,fun x hx ↦ ⟨(hl x).trans (d x hx).length,fun z hz ↦ (d x hx).cells _ (he x z hz)⟩⟩

theorem split (h : Limited W (fun x ↦ join (xs x) (ys x))) :
    Limited W xs ∧ Limited W ys := by
  constructor
  · exact h.part (by intro x; simp only [World.join,List.length_cons,List.length_append]; omega)
      (by intro x z hz; exact List.mem_cons_of_mem _ (List.mem_append_left _ hz))
  · exact h.part (by intro x; simp only [World.join,List.length_cons,List.length_append]; omega)
      (by intro x z hz; exact List.mem_cons_of_mem _ (List.mem_append_right _ hz))

theorem get (h : Limited W (fun x ↦ e.arrayWords (A x))) (hi : ∀ x, n x < (A x).size) :
    Limited W (fun x ↦ e.pack ((A x)[n x]'(hi x))) := by
  apply h.part
  · intro x
    have := offsetFits e (A x) ⟨n x,hi x⟩
    dsimp only at this
    rw [Codec.arrayLength]
    omega
  · intro x z hz
    obtain ⟨i,hi'⟩ := List.mem_iff_getElem?.mp hz
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_of_getElem? (e.contentsGet _ (hi x) hi')))

theorem short (h : Limited (X.before n) (fun x ↦ e.arrayWords (A x))) : X.Short e A := by
  obtain ⟨D,d⟩ := h
  refine ⟨D,fun x hx ↦ le_trans ?_ (d x hx).length⟩
  rw [Codec.arrayLength]
  omega

end Limited
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
