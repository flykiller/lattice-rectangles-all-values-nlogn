import FastPanelPoint

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def pace (N : ℕ) := 2*precision N + 69

theorem turn (N : ℕ) : ‖root (grid N)-1‖ ≤ 13 / (2*(grid N:ℝ)) := by
  have hm : (0:ℝ) < grid N := by exact_mod_cast (gridAll N).1
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi/(grid N:ℝ))
  rw [Real.norm_of_nonneg (by positivity)] at h
  have he : root (grid N) = Complex.exp (Complex.I * ↑(2*Real.pi/(grid N:ℝ))) := by
    unfold root
    push_cast
    congr 1
    ring
  rw [he]
  apply h.trans
  field_simp
  linarith only [Real.pi_lt_d4]

theorem inward (N : ℕ) :
    ‖(boosted N : ℂ)-1‖ ≤ 3*(pace N:ℝ) / (4*grid N) := by
  have hm : (0:ℝ) < grid N := by exact_mod_cast (gridAll N).1
  have hr : boosted N = Real.exp (-Safe.depth N) := by
    unfold boosted radius Safe.depth
    push_cast
    congr 1
    ring
  have hu : boosted N < 1 := (radiusUnit _ _ (gridAll N).1).2
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr hu),hr]
  refine le_trans (b := Safe.depth N) (by linarith [Real.add_one_le_exp (-Safe.depth N)]) ?_
  unfold Safe.depth pace
  push_cast
  field_simp
  linarith only [Real.pi_lt_d4,mul_le_mul_of_nonneg_right Real.pi_lt_d4.le
    (Nat.cast_nonneg (α:=ℝ) (precision N))]

end Rectangles.Analysis.Digits.Fast.Panel
