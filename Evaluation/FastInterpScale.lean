import FastPoleCore
import FastSeedBank
import FastFieldCore
import FastInterpColumn
namespace Rectangles.Analysis.Digits.Fast.Interp
open Line Line.Fixed Safe Far Finset
open Series (asC Fraction)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s n k d b : ℕ}

open Nodal (orders)
open Level
variable {a c : ℕ} {w p : Bool}



theorem scaleValid (N m a : ℕ) (hd : d = 1 ∨ d = 2) :
    Ball.Valid a (scaleBall N m a d (Center.prepare N m a)) (((Series.factor N m:ℂ)⁻¹)^d) := by
  constructor
  · simp only [scaleBall,norm_pow,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    exact (pow_le_pow_left₀ (norm_nonneg _) (Center.baseGood N m).bounded d).trans
      (le_add_of_nonneg_right zero_le_one)
  · simp only [scaleBall,Transfer.ratioEq,Nat.cast_one,div_one]
    refine (Center.seedGood N m a hd).trans ?_
    have he : stepSize (a+2) ≤ stepSize a := by
      unfold stepSize
      rw [pow_add]
      norm_num
    exact he.trans (le_mul_of_one_le_left (small _) (by simp))


theorem recipValid (a : ℕ) (v : VecZ) : Ball.Valid a (recipZ v) (asC v)⁻¹ := by
  constructor
  · simp only [recipZ,Nat.cast_one,norm_inv]
    have hi (x : ℤ) (hx : x ≠ 0) : (1:ℝ) ≤ |(x:ℝ)| := by
      exact_mod_cast Int.one_le_abs hx
    by_cases h : v.1 = 0
    · by_cases g : v.2 = 0
      · simp [show asC v = 0 by apply Complex.ext <;> simp [asC,h,g]]
      exact inv_le_one_of_one_le₀ ((hi _ g).trans (Complex.abs_im_le_norm (asC v)))
    exact inv_le_one_of_one_le₀ ((hi _ h).trans (Complex.abs_re_le_norm (asC v)))
  · have he : asC (1,0) = 1 := by apply Complex.ext <;> simp [asC]
    simp only [recipZ,Series.ratioZEq,he,one_div,sub_self,norm_zero,Nat.cast_one,one_mul]
    exact small _

theorem invValid (N s a : ℕ) (r : Row) (hd : d = 1 ∨ d = 2) (left : Bool) :
    let β := Nodal.β N (Line.angle N s) r
    Ball.Valid a (inverseStep N s d a (Center.prepare N (denominator N) a) r left)
      (((if left then -β else β)^d)⁻¹) := by
  let m := denominator N
  let v := Series.rawPhase N s m r.step r.delta
  let z := if left then (-v.1,-v.2) else v
  have hm : 0 < m := by unfold m denominator; positivity
  have he : Nodal.β N (Line.angle N s) r = (Series.factor N m:ℂ)*asC v := by
    have hh := Series.rawPhaseEq N s hm r.step r.delta
    rw [Int.cast_natCast] at hh
    exact hh
  have hz : (if left then -Nodal.β N (Line.angle N s) r else Nodal.β N (Line.angle N s) r) =
      (Series.factor N m:ℂ)*asC z := by
    have hv : asC (-v.1,-v.2) = -asC v := by apply Complex.ext <;> simp [asC]
    cases left <;> simp [z,he,hv]
  have h := (scaleValid N m a hd).product (recipValid a (Center.component z d))
  dsimp only
  rw [hz,mul_pow,mul_inv,← inv_pow,← Center.componentEq z hd]
  exact h

end Rectangles.Analysis.Digits.Fast.Interp
