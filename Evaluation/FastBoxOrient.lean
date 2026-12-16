import FastChartCore
import FastFieldCore
import FastSeriesRow
import FastStripExact
namespace Rectangles.Analysis.Digits.Fast.Box
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N m s l r : ℕ} {C : ChartZ}

open Series


theorem axisEq (N : ℕ) (x : ℤ) (hm : 0 < m) (b u : ℤ) (w : ℕ) :
    Nodal.exponentZ N ((x:ℝ)/m) b u * w =
      (factor N m:ℂ)*asC (axis N x m b u w) := by
  have hg : (Short.modulus N:ℝ) = grid N := by simp [Short.modulus,grid]
  have hp : (0:ℝ) < grid N := by exact_mod_cast (gridAll N).1
  apply Complex.ext <;>
    simp only [Nodal.exponentZ,Nodal.angle,asC,axis,Complex.add_re,Complex.add_im,
      Complex.neg_re,Complex.neg_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,Complex.natCast_re,Complex.natCast_im,zero_mul,mul_zero,
      add_zero,sub_zero,neg_zero,mul_one,zero_add] <;>
    simp only [factor,depth,precision] <;> push_cast
  all_goals try rw [hg]
  all_goals field_simp
  ring


theorem sqEq (p : VecZ) : (sq p:ℝ) = ‖asC p‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [sq,asC,pow_two]

theorem factorPos (N : ℕ) (hm : 0 < m) : 0 < factor N m := by
  have hg := (gridAll N).1
  unfold factor
  positivity


theorem orientEq (N : ℕ) (x : ℤ) (hm : 0 < m) (C : ChartZ) :
    orient N x m C = Nodal.orientZ N ((x:ℝ)/m) C := by
  unfold orient Nodal.orientZ
  apply if_congr _ rfl rfl
  rw [← Int.cast_lt (R:=ℝ),sqEq,sqEq,Nodal.scaleZ,Nodal.scaleZ,axisEq N x hm,
      axisEq N x hm,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (factorPos N hm),mul_lt_mul_iff_of_pos_left (factorPos N hm)]
  exact sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)

end Rectangles.Analysis.Digits.Fast.Box
