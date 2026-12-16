import FastPrepBufferFold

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

variable {b' : α → ℕ} {u' : γ → ℕ} {v' : δ → ℕ}

/-- The slot bound follows uniformly from the bound for values in the input span. -/
theorem Fold.fromSpan (h : Fold e u' k) (s : α → ℕ)
    (g : ∃ D, ∀ x, 2^32 ≤ s x → ∀ z ∈ e.pack (a' x), Width.Small (D*precision (s x)) z) :
    ∃ D, ∀ x, 2^32 ≤ s x → Width.Small (D*precision (s x)) (u' (a' x) : ℤ) := by
  let V : Frame α := ⟨s,fun x ↦ divisionSpace (s x)+(e.pack (a' x)).length,fun _ _ ↦ 0⟩
  let p := fun x ↦ divisionSpace (s x)
  have l : Located V p (fun x ↦ (e.pack (a' x)).length) := by
    refine ⟨fun x _ ↦ (Nat.le_add_right _ _).trans (baseBelow (s x)),fun _ _ ↦ le_rfl,?_⟩
    exact ((Num.const 3).mul (V.beforeInput p)).add (Num.const 2)
  exact h.narrow (W := V.written p (fun x ↦ e.pack (a' x))) (x := a')
    ⟨p,l.writtenSpan g⟩

theorem Fold.items (h : Fold e u' k) (s : Packed W (e.array deflt) A) :
    ∃ D, ∀ x, 2^32 ≤ W.N x → ∀ y ∈ (A x).toList,
      Width.Small (D*precision (W.N x)) (u' y : ℤ) := by
  obtain ⟨_,span⟩ := s
  obtain ⟨D,g⟩ := span.widths
  have ht := h.fromSpan (a' := item A) (fun y ↦ W.N y.1)
  have widths : ∃ D, ∀ x, 2^32 ≤ W.N x → ∀ i : Fin (A x).size,
      Width.Small (D*precision (W.N x)) (u' ((A x)[i.val]) : ℤ) := by
    obtain ⟨L,q⟩ := ht ⟨D,by
      intro y hy z hz
      have hh := g y.1 hy
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hz
      apply hh
      exact List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_of_getElem? (e.contentsGet _ y.2.isLt hi)))⟩
    exact ⟨L,fun x hx i ↦ q ⟨x,i⟩ hx⟩
  obtain ⟨L,b⟩ := widths
  refine ⟨L,fun x hx y hy ↦ ?_⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
  rw [Array.getElem_toList]
  exact b x hx ⟨i,by simpa only [Array.length_toList] using hi⟩

end Buffer
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
