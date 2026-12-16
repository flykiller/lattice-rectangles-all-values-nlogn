import FastFieldCore
import SharedBank
noncomputable section
namespace Rectangles.Analysis.Line
open Finset Polynomial
open scoped Classical

abbrev FieldZ := VecZ → ℂ
def areaZ (s : SliceZ) := regionZ s.A s.B s.a s.b s.l s.r
def twoZ (u v : FieldZ) (x y : ℂ) (i : VecZ) := x*u i + y*v i

def powTwoRead (s : SliceZ) (g u v : FieldZ) (x y : ℂ) (k : ℕ) :=
  combineZ (range (k+1)) (fun j i => g i * u i^j * v i^(k-j))
    (fun j => x^j * y^(k-j) * k.choose j) s.A s.B s.a s.b s.l s.r

theorem powTwoEq (s : SliceZ) (g u v : FieldZ) (x y : ℂ) (k : ℕ) :
    powTwoRead s g u v x y k = ∑ i ∈ areaZ s, g i * twoZ u v x y i ^ k := by
  rw [powTwoRead,combineEq _ _ _ _ _ _ _ s.ordered]
  apply sum_congr rfl
  intro i _
  rw [twoZ,add_pow,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

def twoRead (s : SliceZ) (g u v : FieldZ) (x y : ℂ) (P : ℂ[X]) (n : ℕ) :=
  ∑ k ∈ range n, P.coeff k * powTwoRead s g u v x y k

theorem twoReadEq (s : SliceZ) (g u v : FieldZ) (x y : ℂ) {P : ℂ[X]} {n : ℕ}
    (hd : P.natDegree < n) :
    twoRead s g u v x y P n = ∑ i ∈ areaZ s, g i * P.eval (twoZ u v x y i) := by
  simp only [twoRead,powTwoEq,mul_sum,eval_eq_sum_range' hd]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def powThreeRead (s : SliceZ) (g u v w : FieldZ) (x y h : ℂ) (k : ℕ) :=
  h^k * ∑ j ∈ range (k+1), (k.choose j:ℂ) *
    powTwoRead s (fun i => g i*w i^(k-j)) u v x y j

theorem powThreeEq (s : SliceZ) (g u v w : FieldZ) (x y h : ℂ) (k : ℕ) :
    powThreeRead s g u v w x y h k =
    ∑ i ∈ areaZ s, g i * (h*(twoZ u v x y i+w i)) ^ k := by
  simp only [powThreeRead,powTwoEq,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,add_pow,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

def threeRead (s : SliceZ) (g u v w : FieldZ) (x y h : ℂ) (P : ℂ[X]) (n : ℕ) :=
  ∑ k ∈ range n, P.coeff k * powThreeRead s g u v w x y h k

theorem threeReadEq (s : SliceZ) (g u v w : FieldZ) (x y h : ℂ) {P : ℂ[X]} {n : ℕ}
    (hd : P.natDegree < n) :
    threeRead s g u v w x y h P n =
      ∑ i ∈ areaZ s, g i * P.eval (h*(twoZ u v x y i+w i)) := by
  simp only [threeRead,powThreeEq,mul_sum,eval_eq_sum_range' hd]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- Truncate the two reciprocal series directly, at the same length.
For a double pole the coefficient of (-z)^k is k+1. -/
def poleWeight (d k : ℕ) : ℂ := if d = 2 then (k:ℂ)+1 else 1

def poleSeries (q d : ℕ) : ℂ[X] :=
  ∑ k ∈ range q, C (poleWeight d k) * (-Polynomial.X:ℂ[X])^k

def poleRemainder (q d : ℕ) (z : ℂ) : ℂ :=
  if d = 2 then (q:ℂ)+1+q*z else 1

theorem poleDegree {q : ℕ} (hq : 0 < q) (d : ℕ) : (poleSeries q d).natDegree < q := by
  apply lt_of_le_of_lt (b := q-1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_pow,natDegree_neg,natDegree_X,mul_one,zero_add]
  have := mem_range.mp hk
  omega

theorem poleSeriesEval (q d : ℕ) (hd : d=1 ∨ d=2) (z : ℂ) :
    (poleSeries q d).eval z * (z+1)^d = 1-(-z)^q * poleRemainder q d z := by
  induction q with
  | zero => rcases hd with rfl | rfl <;> simp [poleSeries,poleRemainder]
  | succ q ih =>
    rw [show poleSeries (q+1) d = poleSeries q d + C (poleWeight d q) *
      (-Polynomial.X:ℂ[X])^q from sum_range_succ _ _,eval_add,add_mul,ih,eval_mul,eval_C,
      eval_pow,eval_neg,eval_X,pow_succ (-z)]
    rcases hd with rfl | rfl <;> simp [poleWeight,poleRemainder] <;> ring

theorem poleTail {z : ℂ} {R : ℝ} (hr : 1 ≤ R) (hz : ‖z‖^6 ≤ 1/(64*R))
    (n d : ℕ) :
    ‖(-z)^(6*n) * poleRemainder (6*n) d z‖ ≤ (1/(2*R))^n := by
  have hp : 0 < R := by linarith
  have hu : ‖z‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 1)
    rw [one_pow]
    exact hz.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hg (j : ℕ) : 12*(j:ℝ)+1 ≤ 32^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hm : ‖poleRemainder (6*n) d z‖ ≤ (32:ℝ)^n := by
    refine le_trans ?_ (hg n)
    unfold poleRemainder
    split
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_natCast]
      refine (add_le_add (norm_add_le _ _) (mul_le_of_le_one_right (by positivity) hu)).trans ?_
      rw [Complex.norm_natCast,norm_one]
      push_cast
      linarith
    · rw [norm_one]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [norm_mul,norm_pow,norm_neg,pow_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hz n) hm (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  field_simp
  ring

def inversePoly (d : ℕ) : ℂ[X] := poleSeries (6*94) d

theorem inverseDegree {d : ℕ} (_h : d ≤ 2) : (inversePoly d).natDegree < 564 :=
  poleDegree (by decide) d

theorem inversePolyEq (d : ℕ) (hd : d=1 ∨ d=2) (z : ℂ) :
    (inversePoly d).eval z * (z+1)^d = 1-(-z)^564 * poleRemainder 564 d z :=
  poleSeriesEval _ _ hd _

end Rectangles.Analysis.Line
