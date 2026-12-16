import FastSeedInteger
import SeedPi
import Dyadic

namespace Rectangles.Analysis.Seeds

-- The two arguments lie in the closed right half-plane and have modulus at most 32.

noncomputable section
set_option maxHeartbeats 550000
variable {H k i : ℕ} {u z : ℂ}

def allowance (k i : ℕ) := 3^i * (2048:ℝ) * stepSize (2*k)

theorem reserve (H : ℕ) :
    allowance (steps H) (steps H) * 2^64 ≤ stepSize H / 4 := by
  let l := H+80
  have hh : (3:ℝ)^steps H * 2^l ≤ 2^(2*steps H) := by
    change (3:ℝ)^(3*l)*2^l ≤ 2^(2*(3*l))
    rw [pow_mul,← mul_pow,← mul_assoc,pow_mul (2:ℝ) (2*3) l]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) l
  unfold allowance stepSize
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,inv_eq_one_div,div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  unfold l at hh
  rw [pow_add] at hh
  norm_num at hh ⊢
  nlinarith only [hh,show (0:ℝ) ≤ 3^steps H * 2^H by positivity]

theorem allowanceSmall (hi : i ≤ steps H) : allowance (steps H) i ≤ 1 := by
  have t : stepSize H ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have a : allowance (steps H) i ≤ allowance (steps H) (steps H) := by
    unfold allowance stepSize
    gcongr; norm_num
  have b := reserve H
  norm_num at b
  linarith

theorem squareError (a b : ℂ) :
    ‖a*a-b*b‖ ≤ ‖a-b‖*(‖a-b‖+2*‖b‖) := by
  rw [show a*a-b*b=(a-b)*((a-b)+2*b) by ring,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa [norm_mul] using norm_add_le (a-b) (2*b)

theorem propagated (x : ℕ → ℂ) (hu : 1 ≤ ‖u‖)
    (start : ‖x 0-u‖ + stepSize (2*steps H) ≤ 2048*stepSize (2*steps H))
    (update : ∀ j, ‖x (j+1) - x j*x j‖ ≤ stepSize (2*steps H))
    (hi : i ≤ steps H) :
    ‖x i-u^(2^i)‖ + stepSize (2*steps H) ≤ allowance (steps H) i * ‖u^(2^i)‖ := by
  have hd : 0 ≤ stepSize (2*steps H) := by unfold stepSize; positivity
  induction i with
  | zero =>
    simp only [allowance,pow_zero,pow_one,one_mul]
    exact start.trans (le_mul_of_one_le_right (by positivity) hu)
  | succ i ih =>
    let b := u^(2^i)
    let E := ‖x i - b‖
    have h := ih (by omega)
    have h1 : 1 ≤ ‖b‖ := by rw [show b=u^(2^i) from rfl,norm_pow]; exact one_le_pow₀ hu
    have he : E ≤ ‖b‖ := by
      exact le_trans (le_add_of_nonneg_right hd) (h.trans
        (mul_le_of_le_one_left (norm_nonneg _) (allowanceSmall (by omega))))
    have he' : ‖x i*x i-b*b‖ ≤ E*(3*‖b‖) := (squareError _ _).trans
      (mul_le_mul_of_nonneg_left (by change E + _ ≤ _; linarith) (norm_nonneg _))
    rw [show u^(2^(i+1)) = b*b by unfold b; rw [pow_succ 2 i,pow_mul,pow_two]]
    have hc := (norm_sub_le_norm_sub_add_norm_sub _ (x i*x i) _).trans
      (add_le_add (update i) he')
    have step : allowance (steps H) (i+1) = 3*allowance (steps H) i := by
      unfold allowance; rw [pow_succ]; ring
    rw [step,norm_mul]
    change E + _ ≤ _ * ‖b‖ at h
    linarith only [hc,mul_le_mul_of_nonneg_right h (norm_nonneg b),
      mul_le_mul_of_nonneg_left h1 hd,hd]

def seedArg (z : ℂ) (k : ℕ) := z / 2^k

theorem seedNorm (z : ℂ) (k : ℕ) : ‖seedArg z k‖ = ‖z‖/2^k := by
  simp [seedArg,norm_pow]

theorem seedStart (hz : ‖z‖ ≤ 32) (H : ℕ) (a : ℂ)
    (ha : ‖a-(1+seedArg z (steps H))‖ ≤ 3*stepSize (2*steps H)) :
    ‖a-Complex.exp (seedArg z (steps H))‖ + stepSize (2*steps H) ≤ 2048*stepSize (2*steps H) := by
  let k := steps H
  let t := seedArg z k
  have ht : ‖t‖ ≤ 32 / 2^k := by
    unfold t; rw [seedNorm]; exact div_le_div_of_nonneg_right hz (by positivity)
  have hk : (32:ℝ) ≤ 2^k := by
    exact (by norm_num : (32:ℝ) ≤ 2^5).trans (pow_le_pow_right₀ (by norm_num) (by unfold k steps; omega))
  have h := Complex.norm_exp_sub_one_sub_id_le (ht.trans (by rwa [div_le_one (by positivity)]))
  rw [sub_sub,← norm_neg,neg_sub] at h
  have e : ‖1+t-Complex.exp t‖ ≤ 1024*stepSize (2*k) := by
    refine h.trans ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq ?_)
    rw [stepSize,mul_comm 2 k,pow_mul,div_pow]; ring
  have hj := (norm_sub_le_norm_sub_add_norm_sub _ (1+t) _).trans (add_le_add ha e)
  have hp : 0 ≤ stepSize (2*k) := by unfold stepSize; positivity
  change ‖a-Complex.exp t‖ + stepSize (2*k) ≤ 2048*stepSize (2*k)
  change _ ≤ 3*stepSize (2*k) + _ at hj
  linarith only [hj,hp]

theorem exponential (x : ℕ → ℂ) (hz : ‖z‖ ≤ 32) (hr : 0 ≤ z.re)
    (start : ‖x 0-(1+seedArg z (steps H))‖ ≤ 3*stepSize (2*steps H))
    (update : ∀ j, ‖x (j+1) - x j*x j‖ ≤ stepSize (2*steps H)) :
    ‖x (steps H) - Complex.exp z‖ ≤ stepSize H / 4 := by
  have a : 1 ≤ ‖Complex.exp (seedArg z (steps H))‖ := by
    rw [Complex.norm_exp,Real.one_le_exp_iff]
    rw [seedArg,div_eq_mul_inv,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_pow,← Complex.ofReal_inv,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    positivity
  have e := propagated x a (seedStart hz H _ start) update le_rfl
  have he : Complex.exp (seedArg z (steps H))^(2^steps H) = Complex.exp z := by
    rw [← Complex.exp_nat_mul,seedArg]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ)^steps H ≠ 0)]
  rw [he] at e
  have hc : ‖Complex.exp z‖ ≤ 2^64 := by
    rw [Complex.norm_exp]
    refine le_trans (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)) ?_
    rw [show (32:ℝ) = (32:ℕ) * (1:ℝ) by norm_num,Real.exp_nat_mul]
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 32) (by norm_num)
  exact (le_add_of_nonneg_right (by unfold stepSize; positivity)).trans
    (e.trans ((mul_le_mul_of_nonneg_left hc (by unfold allowance stepSize; positivity)).trans (reserve H)))

end
end Rectangles.Analysis.Seeds
