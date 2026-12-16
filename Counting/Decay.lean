import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Trace
noncomputable section
namespace Rectangles.Analysis.Window
open Real

private theorem squeezeAxis (a b u v : ℝ) (hv : 0 ≤ v) (hu : v < u)
    (he : |a| * u = |b| * v) : a^2 ≤ b^2 ∧ (a ≠ 0 → a^2 < b^2) := by
  by_cases ha : a = 0
  · simp [ha,sq_nonneg]
  have lt : |a| < |b| := by
    by_contra! h
    have e := mul_lt_mul_of_pos_left hu (abs_pos.mpr ha)
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h hv)) (e.trans_eq he)
  have s : a^2 < b^2 := by
    have := pow_lt_pow_left₀ lt (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    simpa only [sq_abs] using this
  exact ⟨s.le, fun _ => s⟩

/-- The ellipse test in A.4 expressed through a complex cosine preimage.
    The same argument covers the degenerate real segment. -/
theorem ellipse (δ : ℝ) (z u : ℂ) (hc : 0 < cos δ)
    (angle : sin δ ^ 2 ≤ 8/9 * sin z.re ^ 2)
    (he : Complex.cos u * (cos δ : ℂ) = Complex.cos z) :
    |u.im| ≤ 3 * |z.im| := by
  by_contra! hu
  have hh : cosh z.im < cosh u.im := cosh_lt_cosh.mpr (by linarith [abs_nonneg z.im])
  have hs : 3 * |sinh z.im| < |sinh u.im| := by
    rw [abs_sinh,abs_sinh]
    apply lt_of_le_of_lt _ (sinh_strictMono hu)
    rw [sinh_three_mul]
    have h : 0 ≤ sinh |z.im| := by rw [← abs_sinh]; exact abs_nonneg _
    linarith [pow_nonneg h 3]
  have re : cos u.re * cos δ * cosh u.im = cos z.re * cosh z.im := by
    have e := congrArg Complex.re he
    rw [Complex.cos_eq u,Complex.cos_eq z] at e
    simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.sub_re,Complex.I_re,Complex.I_im] at e
    linarith
  have im : sin u.re * cos δ * sinh u.im = sin z.re * sinh z.im := by
    have e := congrArg Complex.im he
    rw [Complex.cos_eq u,Complex.cos_eq z] at e
    simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh,← Complex.ofReal_mul,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.sub_im,Complex.I_re,Complex.I_im] at e
    linarith
  have reAbs := congrArg abs re
  rw [abs_mul,abs_mul (cos z.re),abs_of_pos (cosh_pos u.im),abs_of_pos (cosh_pos z.im)] at reAbs
  obtain ⟨c1,c2⟩ := squeezeAxis _ _ _ _ (cosh_pos _).le hh reAbs
  have imAbs : |sin u.re * cos δ| * |sinh u.im| =
      |sin z.re / 3| * (3 * |sinh z.im|) := by
    rw [← abs_mul,im,abs_mul,abs_div,abs_of_pos (show (0:ℝ) < 3 by norm_num)]
    ring
  obtain ⟨s1,s2⟩ := squeezeAxis _ _ _ _ (by positivity) hs imAbs
  have lt : (cos u.re * cos δ)^2 + (sin u.re * cos δ)^2 <
      cos z.re ^ 2 + (sin z.re / 3)^2 := by
    by_cases h : cos u.re = 0
    · have hsin : sin u.re ≠ 0 := by
        intro h'
        have t := sin_sq_add_cos_sq u.re
        rw [h,h'] at t
        norm_num at t
      exact add_lt_add_of_le_of_lt c1 (s2 (mul_ne_zero hsin hc.ne'))
    · exact add_lt_add_of_lt_of_le (c2 (mul_ne_zero h hc.ne')) s1
  rw [mul_pow,mul_pow,← add_mul,cos_sq_add_sin_sq,one_mul] at lt
  linarith [sin_sq_add_cos_sq δ,sin_sq_add_cos_sq z.re]

theorem phaseSum (z : ℂ) : Complex.exp (z*Complex.I) + Complex.exp (-z*Complex.I)
    = 2 * Complex.cos z := by
  rw [← Complex.cos_add_sin_I,← Complex.cos_sub_sin_I]
  ring

theorem phaseNorm (z : ℂ) : ‖Complex.exp (z*Complex.I)‖ = exp (-z.im) := by
  rw [Complex.norm_exp]
  simp

def phase (z : ℂ) := Complex.exp (z * Complex.I)
theorem phaseInv (z : ℂ) : phase z * phase (-z) = 1 := by
  unfold phase
  rw [← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero]

theorem tracePhase (δ : ℝ) (z u : ℂ) (he : Complex.cos u * (cos δ : ℂ) = Complex.cos z)
    (m : ℕ) :
    Polynomial.aeval (phase z ^ 2) (tr (sin δ) m) =
      (phase z * (cos δ : ℂ) * phase u)^m +
      (phase z * (cos δ : ℂ) * phase (-u))^m := by
  apply traceEval
  · have e : phase u + phase (-u) = 2 * Complex.cos u := phaseSum _
    have f : phase z + phase (-z) = 2 * Complex.cos z := phaseSum _
    rw [← mul_add,e]
    calc
      _ = phase z * (2 * (Complex.cos u * (cos δ : ℂ))) := by ring
      _ = _ := by rw [he,← f,mul_add,phaseInv]; ring
  · have e : (cos δ : ℂ)^2 = 1 - (sin δ : ℂ)^2 := by
      exact_mod_cast (show cos δ ^ 2 = 1 - sin δ ^ 2 by linarith [sin_sq_add_cos_sq δ])
    calc
      _ = phase z ^ 2 * (cos δ : ℂ)^2 * (phase u * phase (-u)) := by ring
      _ = _ := by rw [phaseInv,mul_one,e]

theorem traceBound (δ : ℝ) (z : ℂ) (hc : 0 < cos δ)
    (angle : sin δ ^ 2 ≤ 8/9 * sin z.re ^ 2) (m : ℕ) :
    ‖Polynomial.aeval (phase z ^ 2) (tr (sin δ) m)‖ ≤
      2 * (exp (-z.im) * cos δ * exp (3*|z.im|))^m := by
  obtain ⟨u,hu⟩ := Complex.cos_surjective (Complex.cos z / (cos δ : ℂ))
  have he := (div_eq_iff (show (cos δ : ℂ) ≠ 0 by exact_mod_cast hc.ne')).mp hu.symm
  have h := ellipse δ z u hc angle he.symm
  have one (w : ℂ) (hw : -w.im ≤ 3 * |z.im|) :
      ‖(phase z * (cos δ : ℂ) * phase w)^m‖ ≤ (exp (-z.im) * cos δ * exp (3*|z.im|))^m := by
    unfold phase
    rw [norm_pow,norm_mul,norm_mul,phaseNorm,phaseNorm,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hc]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hw) (by positivity)) _
  rw [tracePhase δ z u he.symm,two_mul]
  exact norm_add_le_of_le (one u ((neg_le_abs _).trans h))
    (one (-u) (by simpa using (le_abs_self u.im).trans h))

theorem normalizerBound (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < π/2) (m : ℕ) :
    (exp δ * cos δ)^m ≤ (tr (sin δ) m).eval 1 := by
  have hc := cos_pos_of_mem_Ioo (show δ ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos], h1⟩)
  rw [atOne]
  exact (pow_le_pow_left₀ (by positivity) (expCos δ h0 h1) m).trans
    (le_add_of_nonneg_right (pow_nonneg (sub_nonneg.mpr (sin_le_one _)) _))

theorem boundW (δ : ℝ) (z : ℂ) (h0 : 0 ≤ δ) (h1 : δ < π/2)
    (angle : sin δ ^ 2 ≤ 8/9 * sin z.re ^ 2) (m : ℕ) :
    ‖W (sin δ) m (phase z ^ 2)‖ ≤ 2 * exp (m * (-z.im + 3*|z.im| - δ)) := by
  have hc := cos_pos_of_mem_Ioo (show δ ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos], h1⟩)
  have ht := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  rw [windowEval _ ht,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (normalizer ht m),div_le_iff₀ (normalizer ht m)]
  refine (traceBound δ z hc angle m).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (normalizerBound δ h0 h1 m) (by positivity))
  rw [mul_assoc (2 : ℝ),exp_nat_mul,← mul_pow,exp_sub,exp_add]
  apply le_of_eq
  congr 2
  field_simp

/-- The window suppression estimate on the whole displaced disk in A.4. -/
theorem suppression (δ : ℝ) (z : ℂ) (h0 : 0 ≤ δ) (h1 : δ < π/2)
    (angle : sin δ ^ 2 ≤ 8/9 * sin z.re ^ 2) (m : ℕ)
    (hy : -1 ≤ ((m : ℝ)+1)*z.im) :
    ‖(phase z ^ 2)^(m+1) * W (sin δ) m (phase z ^ 2)‖ ≤
      2 * exp (6 - m * δ) := by
  rw [norm_mul,norm_pow,norm_pow]
  have hnorm : ‖phase z‖ = exp (-z.im) := phaseNorm z
  rw [hnorm]
  refine (mul_le_mul_of_nonneg_left (boundW δ z h0 h1 angle m) (by positivity)).trans ?_
  rw [mul_left_comm,← exp_nat_mul,← exp_nat_mul,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  push_cast
  rcases le_total 0 z.im with h|h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

#print axioms suppression
end Rectangles.Analysis.Window
