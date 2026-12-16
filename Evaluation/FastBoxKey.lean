import FastReaderCore
import FastFieldCore
import FastBoxOrient
import BuildBook
namespace Rectangles.Analysis.Digits.Fast.Box
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N m s l r : ℕ} {C : ChartZ}

open Series



theorem snapEq (N : ℕ) (u v : VecZ) :
    snap N u v = digitZ N (asC u / asC v) := by
  let z := Series.ratioZ u v
  have hd : 0 ≤ z.den := by simp only [z,Series.ratioZ]; positivity
  have he : bits N = Words.digits N := rfl
  rw [← ratioZEq,digitZ,Words.stepEq,← he]
  change (if z.den = 0 then _ else _) = (round ((val z).re / _),round ((val z).im / _))
  split
  · next h => simp [val,h]
  · next h =>
      have hp := lt_of_le_of_ne hd (Ne.symm h)
      rw [nearestEq _ _ hp,nearestEq _ _ hp]
      simp only [val,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,div_one,div_div_eq_mul_div]
      congr 2 <;> ring

theorem keyEq (N : ℕ) (x : ℤ) (hm : 0 < m) (C : ChartZ) :
    key N x m C = Nodal.digitsZ N ((x:ℝ)/m) C := by
  have hf : (factor N m:ℂ) ≠ 0 := by exact_mod_cast (factorPos N hm).ne'
  have hu := axisEq N x hm C.o.1 C.o.2 1
  rw [Nat.cast_one,mul_one] at hu
  simp only [key,axisA,snapEq,Nodal.digitsZ,Nodal.offZ,Nodal.slZ,Nodal.scaleZ,
    hu,axisEq N x hm,mul_div_mul_left _ _ hf]

end Rectangles.Analysis.Digits.Fast.Box
