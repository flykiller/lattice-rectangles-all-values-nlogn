import FastCatalogArithmetic
import FastPoleCenter
import FastCenterSeed
namespace Rectangles.Analysis.Digits.Fast.Center
open Line Line.Fixed Safe Far Line.ZTransform
open Series (Counted asC rawPhase factor)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j m i : ℕ} {w p : Bool}

theorem denPos {v : VecZ} (a : VecZ) (hv : asC v ≠ 0) : 0 < (Series.ratioZ a v).den := by
  change 0 < v.1^2+v.2^2
  by_contra! h
  have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.2]
  have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1]
  exact hv (by apply Complex.ext <;> simp [asC,h1,h2])

theorem roundFraction (f : Series.Fraction) (hf : 0 < f.den) (h t b : ℕ) (ht : 0 < t) :
    shrink (4*(t:ℤ)*f.den) (f.re*h,f.im*h) =
      encode b ((Series.val f / (2:ℂ)^(b+2)) * ((h:ℂ)/t)) := by
  have hp : 0 < 4*(t:ℤ)*f.den := by positivity
  have hr : (0:ℝ) < t := by exact_mod_cast ht
  have hd : (0:ℝ) < f.den := by exact_mod_cast hf
  have he : (2:ℂ)^(b+2) = Complex.ofReal ((2:ℝ)^(b+2)) := by simp
  have hu : (h:ℂ)/t = Complex.ofReal ((h:ℝ)/t) := by simp
  rw [he,hu]
  apply Prod.ext <;>
    simp only [ZTransform.shrink,nearestEq _ _ hp,encode,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.div_ofReal_re,Complex.div_ofReal_im,Series.val,
      mul_zero,sub_zero,zero_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] <;>
    congr 1 <;> rw [pow_add] <;> field_simp <;> ring

theorem divideRoundEq (a v : VecZ) (h t b : ℕ) (ht : 0 < t) (hv : asC v ≠ 0) :
    divideRound a v h t =
      encode b (unpack (b+2) a * (((h:ℂ)/t)/asC v)) := by
  rw [divideRound,roundFraction _ (denPos a hv) h t b ht,Series.ratioZEq,scaleCast]
  congr 1
  simp only [div_eq_mul_inv]
  ring

end Rectangles.Analysis.Digits.Fast.Center
