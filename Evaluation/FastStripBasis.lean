import FastChartCore
import FastLeafRead
import SamplePath
namespace Rectangles.Analysis.Digits.Fast.Strip
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {N s m : ℕ} {D : ℤ}

-- All lengths in the reduction have the same positive scale D.





theorem quotientEq (a b : ℤ) : quotient a b = round ((a:ℝ)/b) := by
  unfold quotient
  split
  · rw [nearestEq _ _ (by omega),Int.cast_neg,Int.cast_neg,neg_div_neg_eq]
  split
  · rename_i h; simp [h]
  · exact nearestEq _ _ (by omega)

theorem ordinateEq (a : ℤ) (hD : 0 < D) (m : ℕ) (u : VecZ) :
    errY (factorZ m) ((a:ℝ)/D) u = (ordinate a D m u:ℝ)/D := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  unfold errY ordinate factorZ
  push_cast
  field_simp

theorem normEq (a : ℤ) (hD : 0 < D) (m : ℕ) (u : VecZ) :
    sizeZ (factorZ m) ((a:ℝ)/D) u = (normZ a D m u:ℝ)/D := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  rw [sizeZ,ordinateEq a hD,abs_div,abs_of_pos hd,normZ]
  push_cast
  rw [eq_div_iff hd.ne',max_mul_of_nonneg _ _ hd.le,div_mul_cancel₀ _ hd.ne']

theorem pivotEq (a : ℤ) (hD : 0 < D) (m : ℕ) (u v : VecZ) :
    pivotInt a D m u v = pivotZ (factorZ m) ((a:ℝ)/D) u v := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have he : |(ordinate a D m u:ℝ)| ≤ |(u.1:ℝ)| *D ↔ |ordinate a D m u| ≤ |u.1| *D := by
    norm_cast
  simp only [pivotZ,ordinateEq a hD,abs_div,abs_of_pos hd,div_le_iff₀ hd,he,
    div_div_div_cancel_right₀ hd.ne',pivotInt,quotientEq]

theorem reduceEq (a : ℤ) (hD : 0 < D) (m n : ℕ) (u v : VecZ) :
    reduceInt a D m n u v = reduceZ (factorZ m) ((a:ℝ)/D) n u v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    have hd : (0:ℝ) < D := by exact_mod_cast hD
    have hc (w : VecZ) :
        3*sizeZ (factorZ m) ((a:ℝ)/D) u ≤ 4*sizeZ (factorZ m) ((a:ℝ)/D) w ↔
        3*normZ a D m u ≤ 4*normZ a D m w := by
      rw [normEq a hD,normEq a hD,← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hd]
      norm_cast
    simp only [reduceInt,reduceZ,hc,Line.shrink,shear,pivotEq a hD,ih]

end Rectangles.Analysis.Digits.Fast.Strip
