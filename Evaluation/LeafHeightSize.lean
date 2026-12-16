import FastLeafSearch
namespace Rectangles.LeafHeight
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {M : Submonoid ℂ} {S T : Set ℂ} {x y z : ℂ} {n k c d : ℕ}

-- Length of an integral linear combination of monomials times residuals.
inductive Len (M : Submonoid ℂ) (S : Set ℂ) : ℕ → ℂ → Prop
  | zero : Len M S 0 0
  | gen {x : ℂ} : x ∈ S → Len M S 1 x
  | add {i j : ℕ} {a b : ℂ} : Len M S i a → Len M S j b → Len M S (i+j) (a+b)
  | neg {i : ℕ} {a : ℂ} : Len M S i a → Len M S i (-a)
  | shift {i : ℕ} {a b : ℂ} : b ∈ M → Len M S i a → Len M S i (b*a)
  | mono {i j : ℕ} {a : ℂ} : i ≤ j → Len M S i a → Len M S j a

theorem Len.map (h : Len M S n x) (t : ℂ) (ht : ∀ a ∈ S, Len M T k (t*a)) :
    Len M T (n*k) (t*x) := by
  induction h with
  | zero => rw [zero_mul,mul_zero]; exact .zero
  | gen hx => rw [one_mul]; exact ht _ hx
  | add _ _ h₁ h₂ => rw [add_mul,mul_add]; exact h₁.add h₂
  | neg _ ih => rw [mul_neg]; exact ih.neg
  | shift hb _ ih => rw [mul_left_comm]; exact ih.shift hb
  | mono h _ ih => exact ih.mono (Nat.mul_le_mul_right _ h)

def mix (S T : Set ℂ) := Set.image2 (· * ·) S T
theorem Len.prod (h : Len M S n x) (g : Len M T k y) :
    Len M (mix S T) (n*k) (x*y) := by
  rw [mul_comm x]
  apply h.map
  intro a ha
  rw [mul_comm y,← mul_one k]
  exact g.map a fun b hb => .gen ⟨a,ha,b,hb,rfl⟩

theorem Len.times (h : Len M S n x) (m : ℕ) : Len M S (n*m) (x*(m:ℂ)) := by
  induction m with
  | zero => simp only [Nat.cast_zero,mul_zero]; exact .zero
  | succ m ih => rw [Nat.cast_succ,Nat.mul_succ,mul_add,mul_one]; exact ih.add h

theorem Len.sum {f : ℕ → ℂ} {g : ℕ → ℕ} (h : ∀ i ∈ range n, Len M S (g i) (f i)) :
    Len M S (∑ i ∈ range n, g i) (∑ i ∈ range n, f i) := by
  induction n with
  | zero => simp only [range_zero,sum_empty]; exact .zero
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (ih fun i hi => h i (by simp at hi ⊢; omega)).add (h n (by simp))

theorem uniform (hs : S.Finite) {f : ℂ → ℂ}
    (h : ∀ a ∈ S, ∃ k, Len M T k (f a)) : ∃ k, ∀ a ∈ S, Len M T k (f a) := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨k,hk⟩ := h a (by simp)
    obtain ⟨m,hm⟩ := ih (fun x hx => h x (Set.mem_insert_of_mem _ hx))
    refine ⟨k+m,fun x hx => ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hh
    · exact hk.mono (by omega)
    · exact (hm _ hh).mono (by omega)

def Rate (M : Submonoid ℂ) (c : ℕ) (x : ℂ) :=
  ∃ (S : Set ℂ) (b : ℕ), S.Finite ∧ ∀ n : ℕ, Len M S (b*c^n) (x^n)

def Ht (M : Submonoid ℂ) (c : ℕ) (x : ℂ) :=
  ∃ t : ℂ, t ≠ 0 ∧ Rate M c t ∧ Rate M c (t*x)

