import FastReadBranch

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

open Calc
variable {A B C : α → List ℤ}

/-- A contiguous list of words whose base address is computable. For
    each element the representation includes its signed width and the
    bound needed for the indirect read. -/
structure Span (W : World α) (n : α → ℕ) (A : α → List ℤ) : Prop where
  start : Num W.env n
  widths : ∃ D, ∀ x, 2^32 ≤ W.N x → ∀ z ∈ A x, Width.Small (D*precision (W.N x)) z
  data : ∀ x {m w : ℕ} {M : Mem w}, W.loaded x m M →
    ∀ (i : ℕ) (z : ℤ), (A x)[i]? = some z → n x+i < m ∧ M (n x+i) = (z:Word w)

namespace Span

theorem pull (h : W.Span n A) (q : β → α) :
    (W.pull q).Span (fun y ↦ n (q y)) (fun y ↦ A (q y)) := by
  obtain ⟨D,t⟩ := h.widths
  exact ⟨pullNum h.start q,⟨D,fun y ↦ t (q y)⟩,fun y ↦ h.data (q y)⟩

theorem eq (h : W.Span n A) (he : ∀ x, A x = B x) : W.Span n B := (funext he) ▸ h

theorem field (h : W.Span n A) (q : α → ℕ) (he : ∀ x, (A x)[q x]? = some (f x)) :
    W.Field (fun x ↦ n x+q x) f := by
  obtain ⟨D,t⟩ := h.widths
  refine ⟨⟨D,fun x hn ↦ t x hn _ (List.mem_of_getElem? (he x))⟩,
    fun x _ _ _ hl ↦ h.data x hl _ _ (he x)⟩

theorem read (h : W.Span n A) (hp : Num W.env p) (he : ∀ x, (A x)[p x]? = some (f x)) :
    Z W.env f := (h.field p he).z (h.start.add hp)

theorem slice (h : W.Span n A) (hp : Num W.env p)
    (he : ∀ x i z, (B x)[i]? = some z → (A x)[p x+i]? = some z) :
    W.Span (fun x ↦ n x+p x) B := by
  obtain ⟨D,t⟩ := h.widths
  refine ⟨h.start.add hp,⟨D,?_⟩,?_⟩
  · intro x hn z hz
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hz
    exact t x hn z (List.mem_of_getElem? (he x i z hi))
  · intro x m w M hl i z hz
    rw [Nat.add_assoc]
    exact h.data x hl _ z (he x i z hz)

theorem fst (h : W.Span n (fun x ↦ A x ++ B x)) : W.Span n A := by
  obtain ⟨D,t⟩ := h.widths
  refine ⟨h.start,⟨D,fun x hn z hz ↦ t x hn z (List.mem_append_left _ hz)⟩,?_⟩
  intro x m w M hl i z hz
  apply h.data x hl i z
  have hi : i < (A x).length := List.getElem?_eq_some_iff.mp hz |>.choose
  exact (List.getElem?_append_left hi).trans hz

theorem snd (h : W.Span n (fun x ↦ A x ++ B x))
    (ha : Num W.env (fun x ↦ (A x).length)) :
    W.Span (fun x ↦ n x+(A x).length) B := by
  apply h.slice ha
  intro x i z hz
  simp only [List.getElem?_append_right (Nat.le_add_right (A x).length i),
    Nat.add_sub_cancel_left,hz]

end Span
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
