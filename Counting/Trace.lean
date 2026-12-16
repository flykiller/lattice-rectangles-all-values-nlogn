import Window
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Rectangles.Analysis.Window
open Finset Polynomial
open scoped Matrix
open Real

theorem recurrence (τ : ℝ) (m : ℕ) :
    tr τ (m+2) = (1+X)*tr τ (m+1) - (X*(1-C τ ^ 2))*tr τ m := by
  have sq : B τ ^ 2 = (1+(X : ℝ[X])) • B τ - (X*(1-C τ ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ[X]) := by
    ext i j : 1
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp [B,pow_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  unfold tr
  rw [Nat.add_comm m 2,pow_add, sq,
    sub_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,← pow_succ',Matrix.trace_sub,
    Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]

theorem traceEval (τ : ℝ) (z a b : ℂ)
    (hs : a+b = 1+z) (hp : a*b = z*(1-(τ : ℂ)^2)) (m : ℕ) :
    aeval z (tr τ m) = a^m + b^m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [tr]; norm_num [map_ofNat]
  | one => simp [tr,Matrix.trace_fin_two,B,hs]
  | more m h₁ h₂ =>
    rw [recurrence,map_sub,map_mul,map_mul,h₁,h₂,map_add,map_one,aeval_X,map_mul,
      aeval_X,map_sub,map_one,map_pow,aeval_C]
    change (1+z)*(a^(m+1)+b^(m+1)) - z*(1-(τ : ℂ)^2)*(a^m+b^m) = _
    rw [← hs,← hp]
    simp only [pow_succ]
    ring

theorem atOne (τ : ℝ) (m : ℕ) :
    (tr τ m).eval 1 = (1+τ)^m + (1-τ)^m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [tr]; norm_num
  | one => simp [tr,Matrix.trace_fin_two,B]
  | more m h₁ h₂ =>
    rw [recurrence,eval_sub,eval_mul,eval_mul,h₁,h₂]
    simp only [eval_add,eval_one,eval_X,eval_mul,eval_sub,eval_pow,eval_C,pow_succ]
    ring

theorem windowEval (τ : ℝ) (ht : 0 ≤ τ) (m : ℕ) (z : ℂ) :
    W τ m z = aeval z (tr τ m) / (((tr τ m).eval 1 : ℝ) : ℂ) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (trDegree ht m))]
  unfold W weight
  simp only [div_eq_mul_inv, Finset.sum_mul,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.real_smul]
  apply Finset.sum_congr rfl
  intros
  ring

theorem expCos (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < π/2) :
    Real.exp δ * cos δ ≤ 1 + sin δ := by
  let f (x : ℝ) := 1 + sin x - Real.exp x * cos x
  have hd (x : ℝ) : HasDerivAt f (cos x - (Real.exp x * cos x + Real.exp x * (-sin x))) x :=
    ((Real.hasDerivAt_sin x).const_add 1).sub ((Real.hasDerivAt_exp x).mul (Real.hasDerivAt_cos x))
  have mon : MonotoneOn f (Set.Icc 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x).deriv]
    have hb : x ∈ Set.Icc 0 δ := interior_subset hx
    have hp := Real.cos_pos_of_mem_Ioo (show x ∈ Set.Ioo (-(π/2)) (π/2) from
      ⟨by linarith [hb.1,pi_pos],lt_of_le_of_lt hb.2 h1⟩)
    have hxt := Real.le_tan hb.1 (lt_of_le_of_lt hb.2 h1)
    rw [Real.tan_eq_sin_div_cos] at hxt
    have ha := (le_div_iff₀ hp).mp hxt
    have he := Real.add_one_le_exp (-x)
    rw [Real.exp_neg] at he
    have haux : 1 - (Real.exp x)⁻¹ ≤ x := by linarith
    have hc := mul_le_mul_of_nonneg_right haux hp.le
    have hel := mul_le_mul_of_nonneg_left (hc.trans ha) (Real.exp_pos x).le
    rw [← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ (Real.exp_pos x).ne'] at hel
    linarith
  have he := mon (Set.left_mem_Icc.mpr h0) (Set.right_mem_Icc.mpr h0) h0
  simp [f] at he
  linarith
end Rectangles.Analysis.Window
