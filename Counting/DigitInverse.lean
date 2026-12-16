import FastSeedCode
import DigitCore

namespace Rectangles.Analysis.Digits
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192



noncomputable section
variable {a : Code} {x y : ℂ} {Q : ℕ}

theorem recipEq (B H : ℕ) (v : VecZ) (h : unpack H v ≠ 0) :
    recipZ B H v = encode B (unpack H v)⁻¹ := by
  have hd : 0 < v.1^2+v.2^2 := by
    by_contra! h'
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1]
    exact h (by apply Complex.ext <;> simp [unpack,h1,h2])
  have hd' : (0:ℝ) < (v.1:ℝ)^2+(v.2:ℝ)^2 := by exact_mod_cast hd
  have he : Complex.normSq (unpack H v) =
      ((v.1:ℝ)^2+(v.2:ℝ)^2)/((2:ℝ)^H)^2 := by
    simp only [Complex.normSq_apply,unpack]
    ring
  simp only [recipZ,nearestEq _ _ hd,encode,Complex.inv_re,Complex.inv_im,
    he]
  simp only [unpack]
  have aux (r s d t : ℝ) (hd : 0 < d) (hs : 0 < s) :
      r*(d*t)/s = r/d/(s/d^2)*t := by
    field_simp
  apply Prod.ext <;> dsimp only <;> congr 1 <;> push_cast <;> rw [pow_add]
  · exact aux _ _ ((2:ℝ)^H) ((2:ℝ)^B) (by positivity) hd'
  · rw [← neg_div]
    exact aux _ _ ((2:ℝ)^H) ((2:ℝ)^B) (by positivity) hd'

theorem invEstimate (hx : x ≠ 0) (hq : ‖x⁻¹‖ ≤ (Q:ℝ)) (B : ℕ)
    (hy : ‖y-x‖ ≤ stepSize (B+extra (2*Q*Q))) :
    y ≠ 0 ∧ ‖y⁻¹-x⁻¹‖ ≤ stepSize B/4 := by
  let e := stepSize (B+extra (2*Q*Q))
  have he : 2*(Q:ℝ)*Q*e ≤ stepSize B/4 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using extraStep B (2*Q*Q)
  have hp : (0:ℝ) < Q := (norm_pos_iff.mpr (inv_ne_zero hx)).trans_le hq
  have h1 : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q from Nat.succ_le_of_lt (by exact_mod_cast hp))
  have hm : 1 ≤ (Q:ℝ)*‖x‖ := by
    rw [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr hx)] at hq
    exact hq
  have hu : 1 ≤ 2*(Q:ℝ)*‖y‖ := by
    have hh := norm_sub_norm_le x y
    rw [norm_sub_rev] at hh
    have hs : (Q:ℝ)*e ≤ 1/2 := by
      have h := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (Q:ℝ)*e from
        mul_nonneg hp.le (small _))
      linarith only [h,he,stepSmall B,small B]
    have ha : ‖x‖-‖y‖ ≤ e := hh.trans hy
    linarith only [mul_le_mul_of_nonneg_left ha hp.le,hm,hs]
  have h0 : y ≠ 0 := by intro h; simp [h] at hu; norm_num at hu
  have hv : ‖y⁻¹‖ ≤ 2*(Q:ℝ) := by
    rwa [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr h0)]
  refine ⟨h0,?_⟩
  rw [show y⁻¹-x⁻¹ = -(y⁻¹*x⁻¹*(y-x)) by field_simp; rw [neg_sub],norm_neg,norm_mul,norm_mul]
  exact (mul_le_mul (mul_le_mul hv hq (norm_nonneg _) (by positivity)) hy (norm_nonneg _)
    (by positivity)).trans he

theorem Good.inverse (h : Good a x) (hx : x ≠ 0) (hq : ‖x⁻¹‖ ≤ (Q:ℝ)) :
    Good (inv Q a) x⁻¹ := by
  refine ⟨hq, fun B => ?_⟩
  obtain ⟨hu,hv⟩ := invEstimate hx hq B (h.accurate _)
  simp only [inv,recipEq _ _ _ hu]
  exact rounded B hv

end
end Rectangles.Analysis.Digits
