import Arc
noncomputable section
namespace Rectangles.Analysis.Window
open Real

variable {m : ℕ} {b : ℝ} {c : ℂ}

/-- Rotate the denominator by the inverse of the real phase. -/
theorem away (z : ℂ) : |sin z.re| ≤ ‖1 - phase z ^ 2‖ := by
  let t := phase (-(z.re : ℂ))
  have ht : ‖t‖ = 1 := by unfold t phase; rw [phaseNorm]; simp
  have hp : phase z = (exp (-z.im) : ℂ) * phase (z.re : ℂ) := by
    unfold phase
    rw [Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    conv => lhs; lhs; rw [← Complex.re_add_im z]
    rw [add_mul,mul_assoc,Complex.I_mul_I,Complex.ofReal_neg]
    ring
  have e : t * phase z ^ 2 = (exp (-z.im) : ℂ)^2 * phase (z.re : ℂ) := by
    rw [hp,mul_pow]
    have ei : phase (z.re : ℂ) * t = 1 := phaseInv _
    calc
      _ = (exp (-z.im) : ℂ)^2 * phase (z.re : ℂ) * (phase (z.re : ℂ) * t) := by ring
      _ = _ := by rw [ei,mul_one]
  have im : (t * (1 - phase z ^ 2)).im = -(1 + exp (-z.im)^2) * sin z.re := by
    rw [mul_sub,mul_one,e,← Complex.ofReal_pow]
    unfold t phase
    rw [← Complex.ofReal_neg,Complex.sub_im,Complex.exp_ofReal_mul_I_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_im,sin_neg]
    ring
  have bound := Complex.abs_im_le_norm (t * (1 - phase z ^ 2))
  rw [im,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 1 + exp (-z.im)^2),
      norm_mul,ht,one_mul] at bound
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [sq_nonneg (exp (-z.im))])) bound

theorem denom (h : Arc m b c) (z : ℂ) (hz : ‖z-c‖ ≤ 1/((m : ℝ)+1)) :
    1 / ((m : ℝ)+1) ≤ ‖1 - phase z ^ 2‖ := by
  have hx := (Complex.abs_re_le_norm (z-c)).trans hz
  rw [Complex.sub_re,abs_sub_comm] at hx
  have hsin := Real.mul_le_sin (abs_nonneg c.re) h.centered
  have hc : sin |c.re| ≤ |sin c.re| := by
    rcases le_total 0 c.re with hp|hp
    · rw [abs_of_nonneg hp]; exact le_abs_self _
    · rw [abs_of_nonpos hp,sin_neg]; exact neg_le_abs _
  have hdiff := (abs_abs_sub_abs_le_abs_sub (sin c.re) (sin z.re)).trans
    ((lipschitzSin c.re z.re).trans hx)
  have hl : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d4]
  apply le_trans _ (away z)
  linarith [h.separated,h.inactive,mul_le_mul_of_nonneg_right hl (abs_nonneg c.re),
    (le_abs_self _).trans hdiff,h.pos]

def D (m : ℕ) (b : ℝ) (X : ℂ) :=
  X^(m+1) * W (sin (15/16*b)) m X * (X / (1-X))
def Dphase (m : ℕ) (b : ℝ) (z : ℂ) := D m b (phase z ^ 2)

theorem tailBound (h : Arc m b c) (z : ℂ) (hz : ‖z-c‖ ≤ 1/((m : ℝ)+1)) :
    ‖Dphase m b z‖ ≤ cap m b * (2*((m : ℝ)+1)) := by
  have hden := denom h z hz
  have hpos : 0 < ‖1-phase z^2‖ := lt_of_lt_of_le (by positivity) hden
  have hmag : ‖phase z^2‖ ≤ 1 + ‖1-phase z^2‖ := by
    have ht := norm_sub_le (1 : ℂ) (1 - phase z^2)
    rw [show (1 : ℂ) - (1 - phase z^2) = phase z^2 by ring,norm_one] at ht
    exact ht
  have hA : ‖phase z ^ 2 / (1 - phase z ^ 2)‖ ≤ 2*((m : ℝ)+1) := by
    rw [norm_div,div_le_iff₀ hpos]
    rw [div_le_iff₀ (by positivity)] at hden
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hpos.le]
  change ‖packet m b z * _‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (arcBound h z hz) hA (norm_nonneg _) (by unfold cap; positivity)

theorem tailCauchy (h : Arc m b c) :
    ‖deriv (Dphase m b) c‖ ≤ cap m b * (2*((m : ℝ)+1)) * ((m : ℝ)+1) := by
  have hp : 0 < 1/((m : ℝ)+1) := by positivity
  have dx : Differentiable ℂ (fun z => phase z ^ 2) :=
    ((differentiable_id.mul_const Complex.I).cexp).pow 2
  have hd : DifferentiableOn ℂ (Dphase m b) (Metric.closedBall c (1/((m : ℝ)+1))) := by
    refine (entire m b).differentiableOn.mul
      (dx.differentiableOn.div ((differentiable_const 1).sub dx).differentiableOn ?_)
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    exact norm_pos_iff.mp (hp.trans_le (denom h z hz))
  have aux := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    hp (hd.diffContOnCl_ball (c := c) (fun _ hx => hx))
    (fun z hz => tailBound h z (by rw [Metric.mem_sphere,dist_eq_norm] at hz; exact hz.le))
  simpa only [one_div, div_inv_eq_mul] using aux

private theorem diffWindow (τ : ℝ) (m : ℕ) : Differentiable ℂ (W τ m) := by
  unfold W
  apply Differentiable.fun_sum
  intro i _
  exact (differentiable_const _).mul (differentiable_id.pow i)

private theorem diffD (m : ℕ) (b : ℝ) (X : ℂ) (ne : 1 - X ≠ 0) :
    DifferentiableAt ℂ (D m b) X := by
  have dx : DifferentiableAt ℂ (fun z : ℂ ↦ z) X := differentiableAt_id
  exact ((dx.pow (m+1)).mul (diffWindow (sin (15/16*b)) m X)).mul
    (dx.div ((differentiableAt_const (1 : ℂ)).sub dx) ne)

private theorem phaseSqDeriv (c : ℂ) :
    HasDerivAt (fun z ↦ phase z ^ 2) (2 * Complex.I * phase c ^ 2) c := by
  have hp : HasDerivAt phase (phase c * Complex.I) c := by
    simpa only [phase, one_mul] using! ((hasDerivAt_id' c).mul_const Complex.I).cexp
  convert hp.fun_pow 2 using 1
  push_cast
  ring

theorem derivChange (h : Arc m b c) :
    deriv (Dphase m b) c = 2 * Complex.I * (phase c ^ 2 * deriv (D m b) (phase c ^ 2)) := by
  have ne : 1-phase c ^ 2 ≠ 0 := by
    apply norm_pos_iff.mp
    exact lt_of_lt_of_le (by positivity) (denom h c (by rw [sub_self,norm_zero]; positivity))
  have df := diffD m b (phase c ^ 2) ne
  exact (df.hasDerivAt.comp c (phaseSqDeriv c)).deriv.trans (by ring)

/-- Explicit constants for both estimates in (12), with K = m + 1 and b = πλ. -/
theorem omitted (h : Arc m b c) (N P : ℕ) (x : ℝ) (hn : 0 < N) (hp : N ≤ 2^P)
    (hx : 0 ≤ x) (width : π * kappa x * P ≤ ((m : ℝ)+1)*b) :
    ‖D m b (phase c ^ 2)‖ ≤ 4 * exp 7 * ((m : ℝ)+1) * (N : ℝ)^(-alpha x) ∧
    ‖phase c ^ 2 * deriv (D m b) (phase c ^ 2)‖ ≤
      2 * exp 7 * ((m : ℝ)+1)^2 * (N : ℝ)^(-alpha x) := by
  have hb := capBound N P x hn hp hx h.narrow width
  constructor
  · have hh := tailBound h c (by rw [sub_self,norm_zero]; positivity)
    exact hh.trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq (by ring))
  · have hh := tailCauchy h
    rw [derivChange h,norm_mul,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one] at hh
    have hh' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*((m : ℝ)+1) by positivity))
      (show 0 ≤ (m : ℝ)+1 by positivity)
    linarith
#print axioms omitted
end Rectangles.Analysis.Window
