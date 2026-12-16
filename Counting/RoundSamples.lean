import FixedCircle
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
open Far Safe Finset Polynomial
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def rate (R : ℝ) := (1/(2*R))^orders
def needBits (R M : ℝ) := Nat.clog 2 ⌈(2*R)^orders*M⌉₊
def reciprocal (R G : ℝ) (u : ℂ) := quant (needBits R (G*‖u‖)) u⁻¹

theorem gridError {R M : ℝ} (hr : 1 ≤ R) :
    stepSize (needBits R M)*M ≤ rate R := by
  have hp : 0 < R := by linarith
  have hu : (2*R)^orders*M ≤ (2:ℝ)^needBits R M :=
    (Nat.le_ceil _).trans (by unfold needBits; exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _)
  rw [stepSize,rate,one_div,inv_pow,inv_mul_le_iff₀ (by positivity),← div_eq_mul_inv,
    le_div_iff₀ (by positivity),mul_comm]
  exact hu

theorem relativeError {R G : ℝ} (hr : 1 ≤ R) (hg : 0 < G) (u : ℂ) :
    ‖reciprocal R G u - u⁻¹‖ ≤ rate R/G * ‖u⁻¹‖ := by
  by_cases hu : u = 0
  · simp [hu,reciprocal,quant,quantReal,Complex.ext_iff]
  rw [norm_inv,← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr hu),le_div_iff₀ hg,
    mul_assoc,mul_comm ‖u‖]
  exact (mul_le_mul_of_nonneg_right (quantBound _ _) (by positivity)).trans (gridError hr)

def nodes (B R : ℝ) (a : ℂ) (i : Fin orders) := a + (mesh B R:ℂ)*fixed i

theorem diskError {B R ε : ℝ} {a z : ℂ} (hm : 0 < mesh B R)
    (hz : dist z a ≤ mesh B R) (u v : Fixed.Samples)
    (hu : ∀ i, ‖u i - v i‖ ≤ ε) :
    ‖(Lagrange.interpolate univ (nodes B R a) u).eval z -
      (Lagrange.interpolate univ (nodes B R a) v).eval z‖ ≤ orders*ε := by
  let f := nodes B R a
  let m := (mesh B R : ℂ)
  have hn : m ≠ 0 := by unfold m; exact_mod_cast hm.ne'
  have hi : Function.Injective f := by
    intro i j h
    exact distinct (mul_left_cancel₀ hn (add_left_cancel h))
  let t := (z-a)/m
  have ht : ‖t‖ ≤ 1 := by
    rw [show t = (z-a)/m from rfl,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),one_mul]
    simpa [dist_eq_norm,m,abs_of_pos hm] using hz
  let P := fun y : Fixed.Samples => Lagrange.interpolate univ f y
  let T := fun y => (P y).comp (C a + C m * Polynomial.X)
  have hd (y) : (T y).natDegree < orders := by
    have hh : (P y).natDegree < orders := by
      by_cases h : P y = 0
      · rw [h,natDegree_zero]; exact Fixed.sizePos
      apply (natDegree_lt_iff_degree_lt h).mpr
      simpa [P] using Lagrange.degree_interpolate_lt y (s:=univ) hi.injOn
    have hc : (C a + C m * Polynomial.X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    unfold T
    rw [natDegree_comp]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ hc).trans_eq (mul_one _)) hh
  have hc (y) (k : ℕ) (hk : k < orders) : (T y).coeff k = Fixed.component y k := by
    have hh : (fun i => (T y).eval (fixed i)) = y := by
      funext i
      simp only [T,eval_comp,eval_add,eval_mul,eval_C,eval_X]
      exact Lagrange.eval_interpolate_at_node y hi.injOn (mem_univ i)
    rw [← Fixed.componentPoly _ (hd y) hk,hh]
  have he (y) : (T y).eval t = (P y).eval z := by
    simp only [T,eval_comp,eval_add,eval_mul,eval_C,eval_X,t,mul_div_cancel₀ _ hn,
      show a + (z - a) = z by ring]
  change ‖(P u).eval z - (P v).eval z‖ ≤ _
  rw [← he,← he v,eval_eq_sum_range' (hd u),eval_eq_sum_range' (hd v),← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => ε) ?_).trans_eq (by simp))
  intro i hi'
  rw [hc _ _ (mem_range.mp hi'),hc _ _ (mem_range.mp hi'),← sub_mul,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans
    (Fixed.componentError hu i)

end Rectangles.Analysis.Line.Nodal
