import FastScaleBound
import RoundBasic
import LineRegular

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed
open TransferWidth (Scalar)
variable {L a : ℕ} {u : VecZ} {z : ℂ} {D : ℝ}

theorem unpackBound (h : ‖unpack a u‖ ≤ (2:ℝ)^L) : Bounded (L+a) u := by
  have aux (x : ℤ) (hx : |(x:ℝ)/(2:ℝ)^a| ≤ 2^L) : Scalar (L+a) x := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^a),div_le_iff₀ (by positivity),
      ← pow_add] at hx
    unfold Scalar CyclicRow.Width.Small
    exact_mod_cast hx
  exact ⟨aux _ ((Complex.abs_re_le_norm _).trans h),aux _ ((Complex.abs_im_le_norm _).trans h)⟩

theorem nodeSeparation (hd : 2 ≤ D) (hz : ‖z‖ = 1/D) :
    z ≠ 0 ∧ ‖z⁻¹‖ ≤ D ∧ Complex.exp z ≠ 1 ∧ ‖(1-Complex.exp z)⁻¹‖ ≤ 2*D := by
  have hp : 0 < ‖z‖ := by rw [hz]; positivity
  have hs : ‖z‖ ≤ 1/2 := by rw [hz]; exact one_div_le_one_div_of_le (by norm_num) hd
  have hb : ‖z‖*(1/2) ≤ ‖1-Complex.exp z‖ := by
    rw [norm_sub_rev,← Eeq,norm_mul]
    exact mul_le_mul_of_nonneg_left (sepE hs) hp.le
  refine ⟨norm_pos_iff.mp hp,by rw [norm_inv,hz,one_div,inv_inv],?_,?_⟩
  · intro he
    rw [he,sub_self,norm_zero] at hb
    linarith
  · rw [norm_inv,← one_div]
    refine (one_div_le_one_div_of_le (by positivity) hb).trans_eq ?_
    rw [hz]
    field_simp

noncomputable def sampleTarget (w : Bool) (z : ℂ) :=
  if w then moment (Complex.exp z) - z⁻¹*z⁻¹ else geom (Complex.exp z) + z⁻¹

theorem targetSize (hd : 2 ≤ D) (hz : ‖z‖ = 1/D) (w : Bool) :
    ‖sampleTarget w z‖ + 1 ≤ 16*D^2 := by
  obtain ⟨_,hi,_,hq⟩ := nodeSeparation hd hz
  have hv : ‖Complex.exp z‖ ≤ 3 := by
    rw [Complex.norm_exp]
    have he := (Complex.re_le_norm z).trans (show ‖z‖ ≤ 1 by
      rw [hz]; exact div_le_one_of_le₀ (by linarith) (by linarith))
    exact (Real.exp_le_exp.mpr he).trans (by linarith [Real.exp_one_lt_d9])
  have hg : ‖geom (Complex.exp z)‖ ≤ 3*(2*D) := by
    rw [geom,div_eq_mul_inv,norm_mul]
    exact mul_le_mul hv hq (norm_nonneg _) (by norm_num)
  cases w
  · have hh := norm_add_le (geom (Complex.exp z)) z⁻¹
    change ‖geom (Complex.exp z) + z⁻¹‖ + 1 ≤ _
    nlinarith
  · have hm : ‖moment (Complex.exp z)‖ ≤ 3*(2*D)^2 := by
      rw [moment,div_eq_mul_inv,← inv_pow,norm_mul,norm_pow]
      exact mul_le_mul hv (pow_le_pow_left₀ (norm_nonneg _) hq _) (sq_nonneg _) (by norm_num)
    have hh := norm_sub_le (moment (Complex.exp z)) (z⁻¹*z⁻¹)
    rw [norm_mul] at hh
    change ‖moment (Complex.exp z) - z⁻¹*z⁻¹‖ + 1 ≤ _
    nlinarith [mul_self_le_mul_self (norm_nonneg _) hi]

#print axioms unpackBound
#print axioms targetSize
end Rectangles.Analysis.Digits.Fast.RegularCount
