import Decay
import Radius
import Mathlib.Analysis.Complex.Liouville

noncomputable section
namespace Rectangles.Analysis.Window
open Real

theorem lipschitzSin (x y : ℝ) : |sin x - sin y| ≤ |x - y| := by
  rw [sin_sub_sin,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := abs_sin_le_abs (x := (x-y)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans (by linarith)

theorem angular (b x y : ℝ) (hb : 0 < b) (hb1 : b ≤ 1/10)
    (hx : b ≤ |x|) (hπ : |x| ≤ π/2) (hy : |x-y| ≤ b/256) :
    sin (15/16*b)^2 ≤ 8/9 * sin y ^ 2 := by
  have hc : b^3 ≤ b/100 := by
    have h := pow_le_pow_left₀ hb.le hb1 2
    linarith [mul_le_mul_of_nonneg_left h hb.le]
  have h1 := sin_gt_sub_cube hb
  have h2 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hπ hx
  have h3 : sin |x| ≤ |sin x| := by
    rcases le_total 0 x with hp|hp
    · rw [abs_of_nonneg hp]; exact le_abs_self _
    · rw [abs_of_nonpos hp,sin_neg]; exact neg_le_abs _
  have h4 := (abs_abs_sub_abs_le_abs_sub (sin x) (sin y)).trans ((lipschitzSin x y).trans hy)
  have h5 : (599/600-1/256)*b ≤ |sin y| := by linarith [(le_abs_self _).trans h4]
  have h6 := pow_le_pow_left₀ (by positivity) h5 2
  rw [sq_abs] at h6
  have h7 : |sin (15/16*b)| ≤ 15/16*b :=
    abs_sin_le_abs.trans_eq (abs_of_pos (by positivity))
  have h8 := pow_le_pow_left₀ (abs_nonneg _) h7 2
  rw [sq_abs] at h8
  nlinarith [sq_nonneg b]

def packet (m : ℕ) (b : ℝ) (z : ℂ) :=
  (phase z ^ 2)^(m+1) * W (sin (15/16*b)) m (phase z ^ 2)

theorem entire (m : ℕ) (b : ℝ) : Differentiable ℂ (packet m b) := by
  have h : Differentiable ℂ (fun z => phase z ^ 2) :=
    ((differentiable_id.mul_const Complex.I).cexp).pow 2
  unfold packet W
  refine (h.pow (m+1)).mul (Differentiable.fun_sum ?_)
  intro i _
  exact (differentiable_const _).mul (h.pow i)

def cap (m : ℕ) (b : ℝ) := 2 * exp (6 - m * (15/16*b))

structure Arc (m : ℕ) (b : ℝ) (c : ℂ) : Prop where
  pos : 0 < b
  narrow : b ≤ 1/10
  separated : 1 / ((m : ℝ)+1) ≤ b/256
  inactive : b ≤ |c.re|
  centered : |c.re| ≤ π/2
  upper : 0 ≤ c.im

variable {m : ℕ} {b : ℝ} {c : ℂ}

theorem arcBound (h : Arc m b c) (z : ℂ) (hz : ‖z-c‖ ≤ 1/((m : ℝ)+1)) :
    ‖packet m b z‖ ≤ cap m b := by
  have hx := (Complex.abs_re_le_norm (z-c)).trans (hz.trans h.separated)
  rw [Complex.sub_re,abs_sub_comm] at hx
  have hy := (Complex.abs_im_le_norm (z-c)).trans hz
  rw [Complex.sub_im,le_div_iff₀ (by positivity)] at hy
  have ht := mul_le_mul_of_nonneg_right (neg_le_abs (z.im - c.im))
    (show 0 ≤ (m : ℝ)+1 by positivity)
  have hi : -1 ≤ ((m : ℝ)+1)*z.im := by
    linarith [mul_nonneg (show 0 ≤ (m : ℝ)+1 by positivity) h.upper]
  have d0 : 0 ≤ 15/16*b := by linarith [h.pos]
  have d1 : 15/16*b < π/2 := by linarith [h.narrow,Real.pi_gt_d4]
  exact suppression _ _ d0 d1 (angular b c.re z.re h.pos h.narrow h.inactive h.centered hx) m hi

theorem arcCauchy (h : Arc m b c) :
    ‖packet m b c‖ ≤ cap m b ∧ ‖deriv (packet m b) c‖ ≤ cap m b * ((m : ℝ)+1) := by
  have hp : 0 < 1 / ((m : ℝ)+1) := by positivity
  refine ⟨arcBound h _ (by simpa using hp.le),?_⟩
  have aux := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := c) (C := cap m b) hp (entire m b).diffContOnCl
    (fun z hz => arcBound h z (by rw [Metric.mem_sphere,dist_eq_norm] at hz; exact hz.le))
  simpa only [one_div, div_inv_eq_mul] using aux

theorem capBound (N P : ℕ) (x : ℝ) (hn : 0 < N) (hp : N ≤ 2^P) (hx : 0 ≤ x)
    (hb : b ≤ 1/10) (width : π * kappa x * P ≤ ((m : ℝ)+1)*b) :
    cap m b ≤ 2 * exp 7 * (N : ℝ)^(-alpha x) := by
  have hl := log_le_log (show 0 < (N : ℝ) by positivity)
    (show (N : ℝ) ≤ 2^P by exact_mod_cast hp)
  rw [log_pow] at hl
  have hk : 0 < kappa x := by unfold kappa; positivity
  have hl2 : 0 < log 2 := by linarith [log_two_gt_d9]
  have ha : 0 ≤ alpha x := by unfold alpha; positivity
  have eq : log 2 * alpha x = 15 * π * kappa x / 16 := by
    unfold alpha
    field_simp
  have ha' := mul_le_mul_of_nonneg_right hl ha
  rw [mul_assoc,eq] at ha'
  unfold cap
  rw [rpow_def_of_pos (by positivity),mul_assoc (2 : ℝ),← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

#print axioms arcCauchy
#print axioms capBound
end Rectangles.Analysis.Window
