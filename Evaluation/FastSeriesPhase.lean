import FastCodeVector
import DigitSum
import FastSeedCode
import FastRegQuery
import FastSeriesBank
import DigitPhase
import SeedPi
namespace Rectangles.Analysis.Digits.Fast.Series
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N m d j n : ℕ}

open Line.ZTransform


theorem piGood : Good piCode (Real.pi:ℂ) := by
  constructor
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    exact_mod_cast Real.pi_lt_four.le
  · intro b
    simp only [piCode,shrinkEq b (b+12)]
    apply rounded
    have he (k : ℕ) (u : ℤ) : unpack k (u,0) = (((u:ℝ)/2^k:ℝ):ℂ) := by
      apply Complex.ext <;> simp only [unpack,Complex.ofReal_re,Complex.ofReal_im,Int.cast_zero,zero_div]
    rw [he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        show b+(b+12) = 2*(b+6) by omega]
    refine (Seeds.piError (b+6)).trans_eq ?_
    rw [stepSize,pow_add]
    ring


def phaseCode (N : ℕ) (x : ℤ) (m b : ℕ) (u : ℤ) :=
  mul (divide (mul (num 2) piCode) (9*(Short.modulus N).toNat*m))
    (vector (rawPhase N x m b u))

theorem phaseGood (N : ℕ) (x : ℤ) (hm : 0 < m) (b : ℕ) (u : ℤ) :
    Good (phaseCode N x m b u) (Nodal.phaseAt N ((x:ℝ)/m) b u) := by
  have he : (Short.modulus N).toNat = grid N := by
    have h : Short.modulus N = (grid N:ℤ) := by simp [Short.modulus,grid]
    rw [h,Int.toNat_natCast]
  have hg := (gridAll N).1
  have hf : Good (divide (mul (num 2) piCode) (9*(Short.modulus N).toNat*m))
      (factor N m:ℂ) := by
    rw [he]
    have h := ((goodNum 2).product piGood).divideNat (show 0 < 9*grid N*m by positivity)
    simpa [factor] using h
  rw [rawPhaseEq N x hm]
  exact hf.product (vectorGood _)

end Rectangles.Analysis.Digits.Fast.Series
