import FastRegQuery
import FastSingleInterval
namespace Rectangles.Analysis.Digits.Fast.Regular
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}

open Metric

theorem atZero (w : Bool) : smooth w 0 = if w then 1 else 0 := by
  cases w <;> simp [smooth,E,dslope_same,Complex.deriv_exp]

theorem evenSmooth (x : ℂ) : smooth true (-x) = smooth true x := by
  by_cases hx : x = 0
  · simp [hx]
  have he : E (-x) = E x / Complex.exp x := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr hx)
    rw [Eeq,Complex.exp_neg,neg_mul,← mul_div_assoc,Eeq]
    field_simp
    ring
  simp only [smooth,ite_true,he,Complex.exp_neg,div_pow,div_div_eq_mul_div]
  rw [sq,inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

theorem oddDeriv : deriv (smooth true) 0 = 0 := by
  have hd : DifferentiableAt ℂ (smooth true) 0 :=
    (smoothDiff true).differentiableAt (closedBall_mem_nhds _ (by norm_num))
  have h := hd.hasDerivAt
  have h' : HasDerivAt (fun z : ℂ => -z) (-1) 0 := (hasDerivAt_id' _).neg
  have ht := (show HasDerivAt (smooth true) (deriv (smooth true) 0) (-(0:ℂ)) by simpa using h).comp 0 h'
  have he : smooth true ∘ (fun z : ℂ => -z) = smooth true := funext evenSmooth
  rw [he,mul_neg_one] at ht
  have hh := h.unique ht
  linear_combination hh / 2

theorem geomDeriv : deriv (smooth false) 0 = -1 := by
  have hd : DifferentiableOn ℂ E (closedBall 0 (1/2)) :=
    (Complex.differentiableOn_dslope (closedBall_mem_nhds _ (by norm_num))).mpr
      Complex.differentiable_exp.differentiableOn
  have h : DifferentiableAt ℂ E 0 := hd.differentiableAt (closedBall_mem_nhds _ (by norm_num))
  have he : E 0 = 1 := by simp [E,dslope_same,Complex.deriv_exp]
  have hu := (((hasDerivAt_id' (0:ℂ)).mul (Complex.hasDerivAt_exp 0)).neg.div h.hasDerivAt
    (by rw [he]; norm_num)).deriv
  simpa [smooth,he] using! hu


theorem poleEq (w : Bool) (v : Fraction × Fraction) :
    Series.val (pole w v) = smooth w 0 * Series.val v.1 + deriv (smooth w) 0 * Series.val v.2 := by
  cases w <;> simp [pole,atZero,oddDeriv,geomDeriv,Series.oppositeEq]

end Rectangles.Analysis.Digits.Fast.Regular
