import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Rectangles.Analysis.Window
open Finset Polynomial
open scoped Matrix
def B (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ[X] :=
  !![1, C τ; X * C τ, X]
def tr (τ : ℝ) (m : ℕ) := Matrix.trace (B τ ^ m)
def weight (τ : ℝ) (m h : ℕ) := (tr τ m).coeff h / (tr τ m).eval 1

variable {τ : ℝ} {m : ℕ}
theorem powerCoeff (ht : 0 ≤ τ) (m : ℕ) (i j : Fin 2) (k : ℕ) :
    0 ≤ ((B τ ^ m) i j).coeff k ∧ (m < k → ((B τ ^ m) i j).coeff k = 0) := by
  induction m generalizing i j k with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    by_cases h : i = j <;> cases k <;> simp [h,coeff_one]
  | succ m ih =>
    rw [pow_succ',Matrix.mul_apply,Fin.sum_univ_two]
    have b00 : B τ 0 0 = 1 := rfl
    have b01 : B τ 0 1 = C τ := rfl
    have b10 : B τ 1 0 = X*C τ := rfl
    have b11 : B τ 1 1 = X := rfl
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · simp only [b00,b01,one_mul,coeff_add,coeff_C_mul]
      change 0 ≤ ((B τ ^ m) 0 j).coeff k + τ * ((B τ ^ m) 1 j).coeff k ∧ _
      refine ⟨add_nonneg (ih 0 j k).1 (mul_nonneg ht (ih 1 j k).1),?_⟩
      intro hk
      have h := (ih 0 j k).2 (by omega)
      have g := (ih 1 j k).2 (by omega)
      simp [h,g]
    · cases k with
      | zero => simp [B,mul_assoc]
      | succ k =>
        simp only [b10,b11,mul_assoc,coeff_add,
          coeff_X_mul,coeff_C_mul]
        change 0 ≤ τ * ((B τ ^ m) 0 j).coeff k + ((B τ ^ m) 1 j).coeff k ∧ _
        refine ⟨add_nonneg (mul_nonneg ht (ih 0 j k).1) (ih 1 j k).1,?_⟩
        intro hk
        have h := (ih 0 j k).2 (by omega)
        have g := (ih 1 j k).2 (by omega)
        simp [h,g]

theorem trCoeff (ht : 0 ≤ τ) (m k : ℕ) :
    0 ≤ (tr τ m).coeff k ∧ (m < k → (tr τ m).coeff k = 0) := by
  rw [tr, Matrix.trace_fin_two, coeff_add]
  refine ⟨add_nonneg (powerCoeff ht m 0 0 k).1 (powerCoeff ht m 1 1 k).1,?_⟩
  intro hk
  rw [(powerCoeff ht m 0 0 k).2 hk,(powerCoeff ht m 1 1 k).2 hk,add_zero]

theorem trDegree (ht : 0 ≤ τ) (m : ℕ) : (tr τ m).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr (fun k => (trCoeff ht m k).2)

theorem constantLower (ht : 0 ≤ τ) (m : ℕ) : 1 ≤ ((B τ ^ m) 0 0).coeff 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Matrix.mul_apply,Fin.sum_univ_two,coeff_add]
    change 1 ≤ (1 * ((B τ ^ m) 0 0)).coeff 0 + (C τ * ((B τ ^ m) 1 0)).coeff 0
    rw [one_mul,coeff_C_mul]
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg ht (powerCoeff ht m 1 0 0).1))

theorem normalizer (ht : 0 ≤ τ) (m : ℕ) : 0 < (tr τ m).eval 1 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (trDegree ht m))]
  simp only [one_pow,mul_one]
  have h : 1 ≤ (tr τ m).coeff 0 := by
    rw [tr,Matrix.trace_fin_two,coeff_add]
    exact (constantLower ht m).trans (le_add_of_nonneg_right (powerCoeff ht m 1 1 0).1)
  exact lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one h)
    (single_le_sum (f := fun i => (tr τ m).coeff i) (fun i _ => (trCoeff ht m i).1)
      (show 0 ∈ range (m+1) by simp))

theorem nonnegative (ht : 0 ≤ τ) (m h : ℕ) : 0 ≤ weight τ m h :=
  div_nonneg (trCoeff ht m h).1 (normalizer ht m).le

theorem normalized (ht : 0 ≤ τ) (m : ℕ) :
    ∑ h ∈ range (m+1), weight τ m h = 1 := by
  unfold weight
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have e := eval_eq_sum_range' (Nat.lt_succ_of_le (trDegree ht m)) 1
  simp only [one_pow,mul_one] at e
  rw [← e,mul_inv_cancel₀ (normalizer ht m).ne']

def W (τ : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  ∑ h ∈ range (m+1), (weight τ m h : ℂ) * z^h
def dotW (τ : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  ∑ h ∈ range (m+1), (h : ℂ) * (weight τ m h : ℂ) * z^h

theorem disk (ht : 0 ≤ τ) (m : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖W τ m z‖ ≤ 1 ∧ ‖dotW τ m z‖ ≤ (m : ℝ) := by
  have one (h : ℕ) : ‖(weight τ m h : ℂ) * z^h‖ ≤ weight τ m h := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonnegative ht m h),norm_pow]
    exact mul_le_of_le_one_right (nonnegative ht m h) (pow_le_one₀ (norm_nonneg _) hz)
  constructor
  · exact (norm_sum_le _ _).trans ((sum_le_sum (fun h _ => one h)).trans_eq (normalized ht m))
  · calc
      _ ≤ ∑ h ∈ range (m+1), (m : ℝ) * weight τ m h := by
        apply norm_sum_le_of_le
        intro h hm
        rw [mul_assoc,norm_mul,Complex.norm_natCast]
        exact mul_le_mul (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hm)) (one h)
          (norm_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by rw [← mul_sum,normalized ht m,mul_one]
#print axioms normalized
#print axioms disk
end Rectangles.Analysis.Window
