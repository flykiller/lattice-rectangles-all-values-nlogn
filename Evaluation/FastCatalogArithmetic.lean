import FastSeriesRatio
import FastBlockWidths

namespace Rectangles.Analysis.Digits.Fast
open Line Line.Fixed Finset
open Nodal (orders)
open Series (asC Fraction)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace Center

theorem scaleCast (a : VecZ) (b : ℕ) :
    unpack b a = asC a / (2:ℂ)^b := by
  rw [show (2:ℂ)^b = Complex.ofReal ((2:ℝ)^b) by simp]
  apply Complex.ext <;> simp only [asC,unpack,Complex.div_ofReal_re,Complex.div_ofReal_im]

end Center

namespace Transfer

theorem ratioEq (b D : ℕ) (v : VecZ) :
    Series.val (ratio b D v) = unpack b v / (D:ℂ) := by
  rw [← Complex.ofReal_natCast]
  apply Complex.ext <;> simp [ratio,Series.val,unpack,div_mul_eq_div_div]

end Transfer

namespace Interp

theorem canonicalSpec (f : Fraction) :
    0 < (canonical f).den ∧ Series.val (canonical f) = Series.val f := by
  unfold canonical
  split_ifs with h h'
  · simp [Series.val,h]
  · simp [Series.val,h']
  · exact ⟨by omega,rfl⟩

theorem valEq (f : Fraction) :
    Series.val f = unpack 0 (f.re,f.im) / (f.den:ℂ) := by
  rw [← Complex.ofReal_intCast]
  apply Complex.ext <;> simp [Series.val,unpack]

end Interp

namespace Interp.Ball

theorem plusEq (u v : Ball) :
    Series.val (plus u v).out = Series.val u.out + Series.val v.out := by
  have hx : (0:ℝ) < (canonical u.out).den := by exact_mod_cast (canonicalSpec u.out).1
  have hy : (0:ℝ) < (canonical v.out).den := by exact_mod_cast (canonicalSpec v.out).1
  conv => rhs; rw [← (canonicalSpec u.out).2,← (canonicalSpec v.out).2]
  apply Complex.ext <;> simp only [plus,Series.val,Complex.add_re,Complex.add_im,
    Int.cast_mul,Int.cast_add] <;> field_simp

theorem productEq (u v : Ball) :
    Series.val (product u v).out = Series.val u.out * Series.val v.out := by
  simp only [valEq,product,vec,Int.cast_mul]
  change unpack 0 (times (vec u.out) (vec v.out)) / _ = _
  rw [show unpack 0 (times (vec u.out) (vec v.out)) = _ from timesEq 0 0 _ _,div_mul_div_comm]
  rfl

end Interp.Ball

namespace Parts

theorem plusEq (x y : Fraction) : Series.val (plus x y) = Series.val x + Series.val y :=
  Interp.Ball.plusEq ⟨x,0⟩ ⟨y,0⟩
theorem timesQEq (x y : Fraction) : Series.val (timesQ x y) = Series.val x * Series.val y :=
  Interp.Ball.productEq ⟨x,0⟩ ⟨y,0⟩
theorem minusEq (x y : Fraction) : Series.val (minus x y) = Series.val x - Series.val y := by
  rw [minus,plusEq,Series.oppositeEq,sub_eq_add_neg]
theorem integerEq (z : ℤ) : Series.val (integer z) = (z:ℂ) := by
  apply Complex.ext <;> simp [integer,Series.val]
theorem dyadicEq (b : ℕ) (v : VecZ) : Series.val (dyadic b v) = unpack b v := by
  rw [dyadic,Transfer.ratioEq,Nat.cast_one,div_one]



theorem powerQEq (z : Fraction) (k : ℕ) :
    Series.val (powerQ z k) = Series.val z ^ k := by
  induction k with
  | zero => simp [powerQ,integerEq]
  | succ k ih => rw [powerQ,timesQEq,ih,pow_succ]

end Parts

namespace Fields
open Polynomial

theorem altEq (n i : ℕ) :
    (∑ k ∈ range (6*n), (-Polynomial.X:ℂ[X])^k).coeff i = (alt n i:ℂ) := by
  have he (k : ℕ) : (-Polynomial.X:ℂ[X])^k = C ((-1:ℂ)^k) * Polynomial.X^k := by
    rw [map_pow,← mul_pow]; simp
  simp only [finsetSum_coeff,he,coeff_C_mul_X_pow]
  simp [alt]

theorem inverseEq (e : Fin 2) (i : ℕ) :
    (inverseCoeff orders e i:ℂ) = (Nodal.inversePoly (e.val+1)).coeff i := by
  have he (k : ℕ) : (-Polynomial.X:ℂ[X])^k = C ((-1:ℂ)^k) * Polynomial.X^k := by
    rw [map_pow,← mul_pow]; simp
  rw [Nodal.inversePoly,poleSeries,finsetSum_coeff]
  simp only [coeff_C_mul,he]
  fin_cases e <;> simp [poleWeight,inverseCoeff,alt,mul_comm]

end Fields

end Rectangles.Analysis.Digits.Fast
