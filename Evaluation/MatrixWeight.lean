import MatrixEven

namespace Rectangles.Analysis.Digits.Fast.Catalogue.Mass
open Line Finset Polynomial
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

noncomputable def last (x : ℚ) : ℚ[X] :=
  C (base:ℚ) * Polynomial.X + C x

theorem twoSlots {P Q : ℚ[X]} (h : Rel P Q) (x : ℚ) (j : ℕ) :
    |(last x * P).coeff (2*j)| + |(last x * P).coeff (2*j+1)| =
      ((base:ℚ)+|x|)*Q.coeff j := by
  obtain ⟨ho,he,hp⟩ := h j
  have hz : (Polynomial.X * P).coeff (2*j) = 0 := by
    cases j with
    | zero => exact coeff_X_mul_zero _
    | succ k =>
      rw [show 2*(k+1)=2*k+1+1 by omega,coeff_X_mul]
      exact (h k).1
  simp only [last,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,hz,ho,he,mul_zero,
    zero_add,add_zero,abs_mul,abs_neg_one_pow,one_mul, abs_of_nonneg hp,
    abs_of_nonneg (Nat.cast_nonneg base : (0:ℚ) ≤ base)]
  ring

theorem sumPair (f : ℕ → ℚ) (n : ℕ) :
    (∑ j ∈ range (2*n), f j) = ∑ j ∈ range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

theorem weight (s : Finset J) (hs : s.card < 47) (x : ℚ) :
    ∑ j ∈ range 94, |(last x * ∏ t ∈ s, alt t).coeff j| =
    ((base:ℚ)+|x|) * ∏ t ∈ s, ((base:ℚ)^2 + (radius t:ℚ)^2) := by
  have he := eval_eq_sum_range' ((posDegree s).trans_lt hs) (1:ℚ)
  simp only [one_pow,mul_one] at he
  rw [show 94 = 2*47 by decide,sumPair]
  simp only [twoSlots (relProd s), ← mul_sum]
  rw [← he, eval_prod]
  simp only [pos, eval_add, eval_mul, eval_C,
    eval_X, mul_one]
  simp only [add_comm]
end Rectangles.Analysis.Digits.Fast.Catalogue.Mass
