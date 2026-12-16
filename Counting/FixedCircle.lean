import SampleOrder
noncomputable section
namespace Rectangles.Analysis.Line.Fixed
set_option maxRecDepth 8192
open Safe Finset Polynomial
open Nodal (orders fixed steps)
open scoped Classical
variable {N d : ℕ}

theorem sizePos : 0 < orders := Nat.succ_pos _
theorem sizeReal : (0:ℝ) < orders := by exact_mod_cast sizePos

abbrev Samples := Fin orders → ℂ
def phaseWeight (d : ℕ) (i : Fin orders) := (fixed i ^ d)⁻¹
def average (v : Samples) := (∑ i, v i) / (orders:ℂ)
def component (v : Samples) (d : ℕ) := average fun i => v i * phaseWeight d i

theorem unitPhase (d : ℕ) (i : Fin orders) : ‖phaseWeight d i‖ = 1 := by
  rw [phaseWeight,norm_inv,norm_pow,Nodal.onCircle,one_pow,inv_one]

theorem mode (hd : d < orders) {k : ℕ} (hk : k < orders) :
    (∑ i : Fin orders, fixed i ^ k * phaseWeight d i) =
      if k = d then (orders:ℂ) else 0 := by
  have he := orthogonal Nodal.primitive hd k
  rw [Nat.mod_eq_of_lt hk,← Fin.sum_univ_eq_sum_range] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro i _
  rw [phaseWeight,fixed,div_pow,div_eq_mul_inv,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    Nat.mul_comm k i.val,Nat.mul_comm d i.val]

theorem componentPoly (P : ℂ[X]) (hp : P.natDegree < orders) (hd : d < orders) :
    component (fun i => P.eval (fixed i)) d = P.coeff d := by
  simp only [component,average,eval_eq_sum_range' hp,sum_mul,mul_assoc]
  rw [sum_comm]
  have hc : (orders:ℂ) ≠ 0 := by exact_mod_cast sizePos.ne'
  rw [sum_eq_single_of_mem d (mem_range.mpr hd)]
  · rw [← mul_sum,mode hd hd,ite_eq_left rfl,mul_div_cancel_right₀ _ hc]
  · intro k hk hkd
    rw [← mul_sum,mode hd (mem_range.mp hk),ite_eq_right hkd,mul_zero]

theorem componentEq (v : Samples) (hd : d < orders) :
    component v d = (Lagrange.interpolate univ fixed v).coeff d := by
  let P := Lagrange.interpolate univ fixed v
  have hp : P.natDegree < orders := by
    by_cases h : P = 0
    · rw [h,natDegree_zero]; exact sizePos
    apply (natDegree_lt_iff_degree_lt h).mpr
    simpa [P] using Lagrange.degree_interpolate_lt v (s:=univ) Nodal.distinct.injOn
  have he : (fun i => P.eval (fixed i)) = v := by
    funext i
    exact Lagrange.eval_interpolate_at_node _ Nodal.distinct.injOn (mem_univ i)
  rw [← componentPoly P hp hd,he]

theorem avgBound {v : Samples} {a : ℝ} (h : ∀ i, ‖v i‖ ≤ a) : ‖average v‖ ≤ a := by
  rw [average,norm_div,Complex.norm_natCast,div_le_iff₀ sizeReal]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => h i)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]))

theorem avgError {v u : Samples} {a : ℝ} (h : ∀ i, ‖v i-u i‖ ≤ a) :
    ‖average v - average u‖ ≤ a := by
  rw [average,average,← sub_div,← sum_sub_distrib]
  exact avgBound (v:=fun i => v i-u i) h

theorem componentBound {v : Samples} {a : ℝ} (h : ∀ i, ‖v i‖ ≤ a) (d : ℕ) :
    ‖component v d‖ ≤ a := by
  apply avgBound
  intro i
  rw [norm_mul,unitPhase,mul_one]
  exact h i

theorem componentError {v u : Samples} {a : ℝ} (h : ∀ i, ‖v i-u i‖ ≤ a) (d : ℕ) :
    ‖component v d - component u d‖ ≤ a := by
  apply avgError
  intro i
  rw [← sub_mul,norm_mul,unitPhase,mul_one]
  exact h i
end Rectangles.Analysis.Line.Fixed
