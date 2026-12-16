import LineRowOrder
import BlockSharp
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
open Polynomial
abbrev Values := Fin 94 → ℂ
def transformV (v : Values) := Lagrange.interpolate univ Wide.fixed v
def nodeBits (N : ℕ) := coeffBits N + precision N + matrixBits + 2
def deltaV (N : ℕ) := ((N:ℝ)+2)*stepSize (nodeBits N)

theorem nodeLinear (hn : 2 ≤ N) : nodeBits N ≤ 9*precision N+74+matrixBits := by
  unfold nodeBits; have := coeffLinear hn; omega

theorem rowMassBound {j : ℕ} (hj : j < 94) : rowMass j ≤ (2:ℝ)^matrixBits := by
  have hh : ⌈matrixMass⌉₊+1 ≤ 2^matrixBits := Nat.le_pow_clog (by decide) _
  have hx : rowMass j ≤ matrixMass :=
    single_le_sum (f:=rowMass) (fun k _ => by unfold rowMass; positivity) (mem_range.mpr hj)
  exact hx.trans ((Nat.le_ceil _).trans (by exact_mod_cast (show ⌈matrixMass⌉₊ ≤ 2^matrixBits by omega)))

theorem deltaBound (N : ℕ) : deltaV N * 2^matrixBits ≤ stepSize (coeffBits N+2) := by
  have hp : (N:ℝ)+2 ≤ (2:ℝ)^precision N := by
    exact_mod_cast (show N+2 ≤ 2^precision N from Nat.le_pow_clog (by decide) _)
  unfold deltaV stepSize nodeBits
  rw [pow_add,pow_add,pow_add,pow_add]
  field_simp
  exact hp

theorem transformError {x y : Values} (h : ∀ i, ‖x i-y i‖ ≤ deltaV N)
    {j : ℕ} (hj : j < 94) :
    ‖(transformV x).coeff j - (transformV y).coeff j‖ ≤ stepSize (coeffBits N+2) := by
  rw [← coeff_sub,transformV,transformV,← map_sub,Lagrange.interpolate_apply,finsetSum_coeff]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (rowMassBound hj)
    (show 0 ≤ deltaV N by unfold deltaV stepSize; positivity)).trans (deltaBound N))
  rw [rowMass,mul_sum]
  apply sum_le_sum
  intro i _
  rw [coeff_C_mul,Pi.sub_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

def trim (N : ℕ) (z : ℂ) :=
  if ‖z‖ ≤ stepSize (coeffBits N+2) then 0 else quant (coeffBits N+2) z

theorem trimBound {x y : ℂ} (h : ‖x-y‖ ≤ stepSize (coeffBits N+2)) :
    ‖trim N x-y‖ ≤ stepSize (coeffBits N) := by
  have hh : ‖trim N x-x‖ ≤ stepSize (coeffBits N+2) := by
    unfold trim
    split
    · simpa using (by assumption : ‖x‖ ≤ stepSize (coeffBits N+2))
    exact quantBound _ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ((add_le_add hh h).trans ?_)
  unfold stepSize
  rw [pow_add]
  field_simp
  norm_num

def storeV (N : ℕ) (x : Values) :=
  ∑ j ∈ range 94, C (trim N ((transformV x).coeff j)) * Polynomial.X^j

theorem storeEmpty {x : Values} (h : ∀ i, ‖x i-(0:Values) i‖ ≤ deltaV N) :
    storeV N x = 0 := by
  apply sum_eq_zero
  intro j hj
  have hh := transformError h (mem_range.mp hj)
  have he : ‖(transformV x).coeff j‖ ≤ stepSize (coeffBits N+2) := by
    simpa only [show transformV 0 = 0 from map_zero _,coeff_zero,sub_zero] using hh
  simp [trim,he]

theorem storeVError {x y : Values} (h : ∀ i, ‖x i-y i‖ ≤ deltaV N)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(storeV N x).eval z - (transformV y).eval z‖ ≤ 94*stepSize (coeffBits N) := by
  have hd : (transformV y).natDegree < 94 := by
    by_cases he : transformV y = 0
    · simp [he]
    apply (natDegree_lt_iff_degree_lt he).mpr
    simpa [transformV] using Lagrange.degree_interpolate_lt y (s := univ) Wide.distinct.injOn
  rw [storeV,eval_finsetSum,eval_eq_sum_range' hd,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => stepSize (coeffBits N)) ?_).trans_eq (by simp))
  intro i hi
  rw [eval_mul,eval_C,eval_pow,eval_X,← sub_mul,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
    (trimBound (transformError h (mem_range.mp hi)))

end Rectangles.Analysis.Line
