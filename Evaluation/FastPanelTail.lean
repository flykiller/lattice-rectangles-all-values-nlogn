import FastPanelBinomial

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

theorem monomial (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1) (i d : ℕ) :
    ‖x^i - expand i d c (x-c)‖ ≤ (i.choose d : ℝ) * ‖x-c‖^d := by
  induction i generalizing d with
  | zero =>
    cases d with
    | zero => simp [expand,evaluate]
    | succ d => simp [start,Nat.choose_eq_zero_of_lt]
  | succ i ih =>
    cases d with
    | zero =>
      simpa [expand,evaluate,norm_pow] using pow_le_one₀ (norm_nonneg x) hx (n := i+1)
    | succ d =>
      have e : x^(i+1) - expand (i+1) (d+1) c (x-c) =
          c * (x^i - expand i (d+1) c (x-c)) + (x-c)*(x^i - expand i d c (x-c)) := by
        rw [grow,pow_succ x]
        ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      refine (add_le_add (mul_le_mul hc (ih (d+1)) (norm_nonneg _) zero_le_one)
        (mul_le_mul_of_nonneg_left (ih d) (norm_nonneg _))).trans_eq ?_
      rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

theorem error (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1) (i d : ℕ) :
    ‖x^i - expand i d c (x-c)‖ ≤ (i * ‖x-c‖)^d := by
  refine (monomial hc hx i d).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow i d) (by positivity)

end Rectangles.Analysis.Digits.Fast.Panel
