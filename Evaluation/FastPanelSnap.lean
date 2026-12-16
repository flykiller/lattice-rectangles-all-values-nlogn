import FastPanelPace

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def pitch (N t : ℕ) := N.sqrt / (2^t * pace N) + 1
def arcPitch (N t : ℕ) := grid N / (13*N.sqrt*2^t) + 1
def lower (p j : ℕ) := (j / p) * p

theorem pitchPos (N t : ℕ) : 0 < pitch N t := Nat.succ_pos _
theorem arcPitchPos (N t : ℕ) : 0 < arcPitch N t := Nat.succ_pos _

theorem roundDown {p : ℕ} (hp : 0 < p) (j : ℕ) :
    lower p j ≤ j ∧ j - lower p j ≤ p-1 := by
  have h := Nat.mod_add_div' j p
  have he := Nat.mod_lt j hp
  unfold lower
  omega

theorem budget (N t : ℕ) : (pitch N t-1) * (2^t * pace N) ≤ N.sqrt := by
  rw [pitch,Nat.add_sub_cancel]
  exact Nat.div_mul_le_self _ _

theorem arcBudget (N t : ℕ) : (arcPitch N t-1) * (13*N.sqrt*2^t) ≤ grid N := by
  rw [arcPitch,Nat.add_sub_cancel]
  exact Nat.div_mul_le_self _ _

theorem normDiff (hz : ‖z‖ ≤ 1) (i : ℕ) : ‖z^i-1‖ ≤ i * ‖z-1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show z^(i+1)-1 = z^i*(z-1)+(z^i-1) by rw [pow_succ]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow]
    refine (add_le_add (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hz)) ih).trans_eq ?_
    push_cast
    ring

theorem snap (hz : ‖z‖ ≤ 1) {p : ℕ} (hp : 0 < p) (j : ℕ) :
    ‖z^j-z^lower p j‖ ≤ ((p-1:ℕ):ℝ) * ‖z-1‖ := by
  obtain ⟨hl,hd⟩ := roundDown hp j
  have h : z^j - z^lower p j = z^lower p j * (z^(j-lower p j)-1) := by
    rw [mul_sub,mul_one,← pow_add,Nat.add_sub_of_le hl]
  rw [h,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
    ((normDiff hz _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (norm_nonneg _)))

end Rectangles.Analysis.Digits.Fast.Panel
