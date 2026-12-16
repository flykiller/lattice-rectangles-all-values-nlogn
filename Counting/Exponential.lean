import Interpolation
noncomputable section
namespace Rectangles.Analysis.Spread
open Finset Polynomial
open scoped Classical ComplexConjugate

def osc (a : ℝ) (x : ℝ) := Complex.exp ((a:ℂ)*Complex.I*x)

theorem normOsc (a x : ℝ) : ‖osc a x‖ = 1 := by
  simp [osc,Complex.norm_exp]

def projection (z : ℂ) (a : ℝ) (k : ℕ) (x : ℝ) :=
  (z*((a:ℂ)*Complex.I)^k * osc a x).re

theorem projectionDeriv (z : ℂ) (a : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (projection z a k) (projection z a (k+1) x) x := by
  let c := (a:ℂ)*Complex.I
  have he := ((((hasDerivAt_id' (x:ℂ)).const_mul c).cexp).const_mul (z*c^k)).real_of_complex
  change HasDerivAt (projection z a k) (z*c^k * (Complex.exp (c*x)*(c*1))).re x at he
  rw [show z*c^k * (Complex.exp (c*x)*(c*1)) = z*c^(k+1) * osc a x by
    change _ = _ * Complex.exp (c*x)
    ring] at he
  exact he

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}

def weight (s : Finset ι) (v : ι → ℝ) (x : ℝ) (i : ι) :=
  (Lagrange.basis s v i).eval x

def interpolant (s : Finset ι) (v : ι → ℝ) (a x : ℝ) :=
  ∑ i ∈ s, (weight s v x i : ℂ) * osc a (v i)

theorem projectionError (z : ℂ) (a x : ℝ) (hv : Set.InjOn v s) :
    |(z * (osc a x - interpolant s v a x)).re| ≤
      ‖z‖ * |a|^s.card * |(Lagrange.nodal s v).eval x| / (s.card.factorial : ℝ) := by
  have hb (y : ℝ) : |projection z a s.card y| ≤ ‖z‖ * |a|^s.card := by
    apply (Complex.abs_re_le_norm _).trans
    simp [normOsc,norm_pow,Real.norm_eq_abs]
  have h := lagrangeBound hv x _ (projectionDeriv z a) hb
  have he : (z * interpolant s v a x).re =
      (Lagrange.interpolate s v (fun i => projection z a 0 (v i))).eval x := by
    rw [interpolant,mul_sum,Complex.re_sum,Lagrange.interpolate_apply,eval_finsetSum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm,eval_mul,eval_C]
    simp [projection,weight,Complex.mul_re,mul_comm]
  rw [mul_sub,Complex.sub_re,he]
  simpa only [projection,pow_zero,mul_one] using h

/-- Project onto the error itself before applying real interpolation.
    This avoids any loss from bounding the two coordinates separately. -/
theorem oscillationError (a x : ℝ) (hv : Set.InjOn v s) :
    ‖osc a x - interpolant s v a x‖ ≤
      |a|^s.card * |(Lagrange.nodal s v).eval x| / (s.card.factorial : ℝ) := by
  let E := osc a x - interpolant s v a x
  by_cases h : E = 0
  · change ‖E‖ ≤ _
    rw [h,norm_zero]
    positivity
  have hp := norm_pos_iff.mpr h
  have hh := projectionError (conj E) a x hv
  change |(conj E * E).re| ≤ _ at hh
  rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _),Complex.norm_conj,sq] at hh
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_div_assoc,← mul_assoc]
  exact hh

#print axioms oscillationError
end Rectangles.Analysis.Spread
