import FastPanelTranslate

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {p : ℝ} {D : ℕ}

theorem shiftError (hn : 0 < N) (b : Bool) (hc : ‖c‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (ht : N.sqrt * ‖y-c‖ ≤ p) (D j : ℕ) :
    ‖coeff N b y j - translate D (coeff N b c) (y-c) j‖ ≤
      (factor b N.sqrt : ℝ) * ((N.sqrt:ℝ)^j * p^(D-j)) := by
  rw [translatedAverage]
  unfold coeff
  apply avgBound hn b
  intro i hi
  rw [entry,← mul_sub,norm_mul,Complex.norm_natCast]
  have hs : (i.choose j : ℝ) ≤ (N.sqrt:ℝ)^j := by
    exact_mod_cast (Nat.choose_le_pow i j).trans (Nat.pow_le_pow_left hi.le j)
  have he : (↑(i-j):ℝ)*‖y-c‖ ≤ p :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : i-j ≤ N.sqrt))
      (norm_nonneg _)).trans ht
  exact mul_le_mul hs ((error hc hy (i-j) (D-j)).trans
    (pow_le_pow_left₀ (by positivity) he _)) (norm_nonneg _) (by positivity)

theorem weightedTerm (hn : 0 < N) (b : Bool) (hc : ‖c‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (ht : N.sqrt * ‖y-c‖ ≤ p) (hz : N.sqrt * ‖z‖ ≤ p^2) (hj : j ≤ D) :
    ‖coeff N b y j * z^j - translate D (coeff N b c) (y-c) j * z^j‖ ≤
      (factor b N.sqrt : ℝ) * p^D * p^j := by
  have hp := le_trans (by positivity) ht
  rw [← sub_mul,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right (shiftError hn b hc hy ht D j)
    (pow_nonneg (norm_nonneg z) j)).trans ?_
  calc
    _ = (factor b N.sqrt : ℝ) * p^(D-j) * (N.sqrt * ‖z‖)^j := by ring
    _ ≤ (factor b N.sqrt : ℝ) * p^(D-j) * (p^2)^j := by gcongr
    _ = _ := by
      rw [← pow_mul,mul_assoc,← pow_add,show D-j+2*j = D+j by omega,pow_add,mul_assoc]

theorem geometric (hp : 0 ≤ p) (hu : p ≤ 1/2) (d : ℕ) :
    ∑ j ∈ range d, p^j ≤ 2 := by
  rw [← mul_le_mul_iff_left₀ (by linarith : 0 < 1-p),geom_sum_mul_neg]
  linarith [pow_nonneg hp d]

end Rectangles.Analysis.Digits.Fast.Panel
