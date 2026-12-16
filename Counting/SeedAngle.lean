import FastSeedInteger
import SeedDrift
import SafeRadius
namespace Rectangles.Analysis.Seeds
open Safe
set_option maxHeartbeats 550000

-- For a requested accuracy H, set k = steps H. Start with a
-- denominator of 2^(2k) and compute the linear term for z/2^k.


def radialFactor (N : ℕ) := 2*(2*precision N+69)

noncomputable section
variable {k N d : ℕ} {c : ℤ}

def argument (axis : Bool) (c : ℤ) (d : ℕ) : ℂ :=
  let r := Real.pi*c/d
  if axis then ⟨0,r⟩ else ⟨r,0⟩

theorem floorDigit (a b : ℤ) (hb : 0 < b) :
    |(↑(a/b):ℝ) - (a:ℝ)/b| ≤ 1 := by
  have hp : (0:ℝ) < b := by positivity
  have h1 : (↑(a/b):ℝ) ≤ (a:ℝ)/b := (le_div_iff₀ hp).mpr
    (by exact_mod_cast Int.ediv_mul_le a hb.ne')
  have h2 : (a:ℝ)/b < (↑(a/b):ℝ)+1 := (div_lt_iff₀ hp).mpr
    (by exact_mod_cast Int.lt_ediv_add_one_mul_self a hb)
  rw [abs_le]
  constructor <;> linarith

theorem linearError (k : ℕ) (hd : 0 < d) (hc : |c| ≤ 6*(d:ℤ)) :
    |(linearDigit k (piNum (k+10)) c d : ℝ) / 2^(2*k) -
      Real.pi*c/d/2^k| ≤ 3*stepSize (2*k) := by
  let n := k+10
  have hh : |(c:ℝ)| ≤ 6*d := by exact_mod_cast hc
  have ht : |(c:ℝ)/d| ≤ 6 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (d:ℝ)),div_le_iff₀ (by positivity)]
    exact hh
  have hp := piError n
  let a := piNum n*c*2^k
  let b := (2:ℤ)^(2*n)*d
  have h0 := floorDigit a b (by unfold b; positivity)
  have he : |(a:ℝ)/b - Real.pi*c/d*2^k| ≤ 1 := by
    rw [show (a:ℝ)/b-Real.pi*c/d*2^k =
      ((piNum n:ℝ)/2^(2*n)-Real.pi)*((c:ℝ)/d)*2^k by
        unfold a b; push_cast; field_simp]
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^k)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hp ht (abs_nonneg _) (by positivity))
      (by positivity : 0 ≤ (2:ℝ)^k)).trans ?_
    unfold n
    rw [pow_add,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    norm_num
    linarith [show (0:ℝ) ≤ 2^k by positivity]
  have h := (abs_sub_le _ _ _).trans (add_le_add h0 he)
  change |(↑(a/b):ℝ) / 2^(2*k) - _| ≤ _
  rw [show Real.pi*c/d/2^k = Real.pi*c/d*2^k/2^(2*k) by
    rw [two_mul k,pow_add]; field_simp,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(2*k)),
    stepSize,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem angleBound (axis : Bool) (hd : 0 < d) (hc : |c| ≤ 6*(d:ℤ)) :
    ‖argument axis c d‖ ≤ 32 := by
  have hb : |Real.pi*c/d| ≤ 32 := by
    have hh : |(c:ℝ)| ≤ 6*d := by exact_mod_cast hc
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : 0 < (d:ℝ)),
      div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le,
      mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (Nat.cast_nonneg (α:=ℝ) d),
      Nat.cast_nonneg (α:=ℝ) d]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  cases axis <;> simpa [argument]

theorem precisionSmall (hn : 2 ≤ N) : precision N ≤ N := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  induction N,hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

theorem radialSmall (hn : 2 ≤ N) : |(radialFactor N:ℤ)| ≤ 6*((↑(9*grid N):ℤ)) := by
  have := precisionSmall hn
  have := (gridAll N).2
  rw [abs_of_nonneg (by positivity)]
  unfold radialFactor
  omega

theorem rotationEq (N : ℕ) :
    Complex.exp (argument true (-2) N) = (root N)⁻¹ := by
  rw [root,← Complex.exp_neg]
  congr 1
  apply Complex.ext <;> simp [argument,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  by_cases h : (N:ℝ) = 0
  · simp [h]
  · field_simp


theorem radialEq (N : ℕ) :
    Complex.exp (argument false (radialFactor N) (9*grid N)) = (boosted N:ℂ)⁻¹ := by
  rw [boosted,radius,← Complex.ofReal_inv,← Real.exp_neg,Complex.ofReal_exp]
  congr 1
  apply Complex.ext <;> simp only [argument, Bool.false_eq_true,ite_false, Complex.ofReal_re, Complex.ofReal_im,radialFactor]
  push_cast
  ring

end
end Rectangles.Analysis.Seeds
