import FastPanelTranslationError

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {p : ℝ} {D : ℕ}

theorem shiftSum (hn : 0 < N) (b : Bool) (hc : ‖c‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (ht : N.sqrt * ‖y-c‖ ≤ p) (hz : N.sqrt * ‖z‖ ≤ p^2) (hu : p ≤ 1/2) (hd : d ≤ D) :
    ‖evaluate d (coeff N b y) z - evaluate d (translate D (coeff N b c) (y-c)) z‖ ≤
      (factor b N.sqrt : ℝ) * p^D * 2 := by
  have hp := le_trans (by positivity) ht
  unfold evaluate
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range d, (factor b N.sqrt : ℝ) * p^D * p^j :=
      norm_sum_le_of_le _ (fun j hj ↦ weightedTerm hn b hc hy ht hz ((mem_range.mp hj).le.trans hd))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geometric hp hu d) (by positivity)

theorem transferred (hn : 0 < N) (b : Bool) (hc : ‖c‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (ht : N.sqrt * ‖y-c‖ ≤ p) (hz : N.sqrt * ‖x-y‖ ≤ p^2) (hu : p ≤ 1/2)
    (hd : d ≤ D) (hm : D ≤ 2*d) :
    ‖value N b x - evaluate d (translate D (coeff N b c) (y-c)) (x-y)‖ ≤
      (factor b N.sqrt : ℝ) * p^D * 3 := by
  have hp := le_trans (by positivity) ht
  have hh : (N.sqrt*‖x-y‖)^d ≤ p^D := by
    refine (pow_le_pow_left₀ (by positivity) hz _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hp (by linarith) hm
  have hh' := (coarseError hn b hy hx d).trans (mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg _))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hh' (shiftSum hn b hc hy ht hz hu hd)).trans_eq (by ring))

def shorter (g : ℕ) := (terms g + 1)/2

theorem lengths (g : ℕ) : shorter g ≤ terms g ∧ terms g ≤ 2 * shorter g := by
  unfold shorter
  omega

theorem distance (N : ℕ) : stepSize (fine N) = stepSize (coarse N)^2 := by
  rw [powerStep,coarse,fine,Nat.mul_comm (share N) 2]

theorem half (N : ℕ) : stepSize (coarse N) ≤ 1/2 := by
  have h : 1 ≤ coarse N := by unfold coarse; have := sharePos N; omega
  simpa only [stepSize,pow_one,one_div] using finer h

end Rectangles.Analysis.Digits.Fast.Panel
