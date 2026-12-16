import SeedAngle
import RoundBasic
noncomputable section
namespace Rectangles.Analysis.Seeds
open Line Line.Fixed

theorem initialError {d : ℕ} {c : ℤ} (k : ℕ) (axis : Bool)
    (hd : 0 < d) (hc : |c| ≤ 6*(d:ℤ)) :
    ‖unpack (2*k) (initial k (piNum (k+10)) axis c d) -
      (1+seedArg (argument axis c d) k)‖ ≤ 3*stepSize (2*k) := by
  let v := linearDigit k (piNum (k+10)) c d
  let r := Real.pi*c/d
  let q := (v:ℝ)/2^(2*k)-r/2^k
  have ha : |q| ≤ 3*stepSize (2*k) := linearError _ hd hc
  have e : unpack (2*k) (initial k (piNum (k+10)) axis c d) -
      (1+seedArg (argument axis c d) k) = if axis then ⟨0,q⟩ else (⟨q,0⟩:ℂ) := by
    rw [seedArg,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_pow,div_eq_mul_inv,← Complex.ofReal_inv]
    cases axis <;> apply Complex.ext <;>
      simp only [initial,unpack,argument,q,r,v,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,ite_true,Bool.false_eq_true,ite_false,Int.cast_add,Int.cast_pow,Int.cast_ofNat,Int.cast_zero,add_div,div_self (by positivity : (2:ℝ)^(2*k) ≠ 0)] <;> ring
  rw [e]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  cases axis <;> simpa using ha

theorem expIntermediate {H i : ℕ} (x : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ ≤ 32) (hr : 0 ≤ z.re)
    (start : ‖x 0-(1+seedArg z (steps H))‖ ≤ 3*stepSize (2*steps H))
    (update : ∀ j, ‖x (j+1) - x j*x j‖ ≤ stepSize (2*steps H))
    (hi : i ≤ steps H) : ‖x i‖ ≤ 2^65 := by
  let u := Complex.exp (seedArg z (steps H))
  have a : 1 ≤ ‖u‖ := by
    rw [show u=Complex.exp (seedArg z (steps H)) from rfl,Complex.norm_exp,Real.one_le_exp_iff]
    rw [seedArg,div_eq_mul_inv,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_pow,← Complex.ofReal_inv,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    positivity
  have e := propagated x a (seedStart hz H _ start) update hi
  have hu : ‖u^(2^i)‖ ≤ 2^64 := by
    have hc : u^(2^steps H) = Complex.exp z := by
      unfold u
      rw [← Complex.exp_nat_mul,seedArg]
      push_cast
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ)^steps H ≠ 0)]
    rw [norm_pow]
    refine le_trans (pow_le_pow_right₀ a (Nat.pow_le_pow_right (by decide : 0 < 2) hi)) ?_
    rw [← norm_pow,hc,Complex.norm_exp]
    refine le_trans (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)) ?_
    rw [show (32:ℝ) = (32:ℕ) * (1:ℝ) by norm_num,Real.exp_nat_mul]
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 32) (by norm_num)
  have he := e.trans (mul_le_of_le_one_left (norm_nonneg _) (allowanceSmall hi))
  have h := norm_add_le (x i - u^(2^i)) (u^(2^i))
  rw [sub_add_cancel] at h
  have hd : 0 ≤ stepSize (2*steps H) := by unfold stepSize; positivity
  linarith only [he,hu,h,hd]

end Rectangles.Analysis.Seeds
