import FastTableLayout
import FastPoleTables

namespace Rectangles.Analysis.Digits.Fast.InterpWidth
open Line
variable {e n : ℕ}

theorem capArray {α : Type} {g : α → ℕ} {v : Array α} (z : α)
    (h : ∀ i < v.size, g (v.getD i z) ≤ e) : Online.cap g v ≤ e := by
  have hh (t : List α) (b : ℕ) (hb : b ≤ e) (ht : ∀ x ∈ t, g x ≤ e) :
      t.foldl (fun u x => max u (g x)) b ≤ e := by
    induction t generalizing b with
    | nil => exact hb
    | cons x t ih =>
      exact ih _ (max_le hb (ht _ List.mem_cons_self)) (fun y hy => ht y (List.mem_cons_of_mem _ hy))
  apply hh _ 0 (Nat.zero_le _)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  have hi' : i < v.size := by simpa using hi
  simpa [Array.getD_eq_getD_getElem?,hi'] using h i hi'

theorem capTab {α : Type} {g : α → ℕ} {v : Fin n → α} (z : α)
    (h : ∀ i, g (v i) ≤ e) : Online.cap g (Array.ofFn v) ≤ e := by
  apply capArray z
  intro i hi
  rw [Array.size_ofFn] at hi
  rw [tabGet v z hi]
  exact h _

end Rectangles.Analysis.Digits.Fast.InterpWidth
