import LineSides
import Mathlib.Analysis.Complex.RemovableSingularity
noncomputable section
namespace Rectangles.Analysis.Line
open Metric Far Finset Polynomial
variable {x : ℂ}
def E := dslope Complex.exp 0
def kernel (w : Bool) (x : ℂ) := if w then moment (Complex.exp x) else geom (Complex.exp x)
def smooth (w : Bool) (x : ℂ) :=
  if w then Complex.exp x / (E x)^2 else -(x*Complex.exp x)/E x
def remPart (w : Bool) := dslope (dslope (smooth w) 0) 0

theorem ds (f : ℂ → ℂ) (z : ℂ) : z * dslope f 0 z = f z - f 0 := by
  simpa using sub_smul_dslope f 0 z

theorem Eeq (x : ℂ) : x * E x = Complex.exp x - 1 := by
  simpa [E] using ds Complex.exp x

theorem sepE (hx : ‖x‖ ≤ 1/2) : 1/2 ≤ ‖E x‖ := by
  by_cases h : x = 0
  · simp [h,E,dslope_same,Complex.deriv_exp]; norm_num
  have he := Complex.norm_exp_sub_one_sub_id_le (show ‖x‖ ≤ 1 by linarith)
  rw [← Eeq,show x * E x - x = x*(E x - 1) by ring,norm_mul,sq] at he
  have ht := le_of_mul_le_mul_left he (norm_pos_iff.mpr h)
  have hl := norm_sub_norm_le (1:ℂ) (E x)
  rw [norm_one,norm_sub_rev] at hl
  linarith

theorem smoothDiff (w : Bool) : DifferentiableOn ℂ (smooth w) (closedBall 0 (1/2)) := by
  have hd : DifferentiableOn ℂ E (closedBall 0 (1/2)) :=
    (Complex.differentiableOn_dslope (closedBall_mem_nhds _ (by norm_num))).mpr
      Complex.differentiable_exp.differentiableOn
  have hn : ∀ x ∈ closedBall (0:ℂ) (1/2), E x ≠ 0 := by
    intro x h
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (sepE (by simpa using h)))
  cases w
  · exact (differentiableOn_id.mul Complex.differentiable_exp.differentiableOn).neg.div hd hn
  · exact Complex.differentiable_exp.differentiableOn.div (hd.pow 2) (fun x hx => pow_ne_zero _ (hn _ hx))

theorem smoothBound (w : Bool) (hx : ‖x‖ ≤ 1/2) : ‖smooth w x‖ ≤ 8 := by
  have he := sepE hx
  have hh := Complex.norm_exp_sub_one_le (show ‖x‖ ≤ 1 by linarith)
  have ht := norm_sub_norm_le (Complex.exp x) (1:ℂ)
  rw [norm_one] at ht
  have hp : 0 < ‖E x‖ := by linarith
  cases w
  · simp only [smooth,Bool.false_eq_true,ite_false,norm_div,norm_neg,norm_mul]
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul hx (show ‖Complex.exp x‖ ≤ 2 by linarith) (norm_nonneg _) (by norm_num)]
  · simp only [smooth,ite_true,norm_div,norm_pow]
    rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem derivBound (w : Bool) : ‖deriv (smooth w) 0‖ ≤ 16 := by
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ) < 1/2) ((smoothDiff w).diffContOnCl_ball (c := 0) (fun _ hx => hx))
    (fun z hz => smoothBound w (by simpa using (sphere_subset_closedBall hz : z ∈ closedBall 0 (1/2))))
  norm_num at h
  exact h

theorem restore (w : Bool) (hx : x ≠ 0) :
    kernel w x = smooth w 0 * (x^2)⁻¹ + deriv (smooth w) 0 * x⁻¹ + remPart w x := by
  have h : kernel w x = smooth w x / x^2 := by
    unfold kernel smooth moment geom
    rw [show 1-Complex.exp x = -(x*E x) by rw [Eeq]; ring]
    cases w <;> simp only [Bool.false_eq_true,ite_false,ite_true,neg_sq,mul_pow,div_eq_mul_inv,
      mul_inv,inv_neg] <;> ring_nf
    rw [sq (x⁻¹),← mul_assoc (Complex.exp x * x), mul_assoc (Complex.exp x) x, mul_inv_cancel₀ hx, mul_one]
  have h1 := ds (smooth w) x
  have h2 := ds (dslope (smooth w) 0) x
  rw [dslope_same] at h2
  rw [h,remPart]
  have he : smooth w x = smooth w 0 + deriv (smooth w) 0 * x +
      dslope (dslope (smooth w) 0) 0 x * x^2 := by linear_combination -h1 - x*h2
  rw [he,add_div,add_div,mul_div_cancel_right₀ _ (pow_ne_zero _ hx),div_eq_mul_inv,
    sq,← div_div,mul_div_cancel_right₀ _ hx,div_eq_mul_inv]

theorem remDiff (w : Bool) : DifferentiableOn ℂ (remPart w) (closedBall 0 (1/2)) := by
  apply (Complex.differentiableOn_dslope (closedBall_mem_nhds _ (by norm_num))).mpr
  exact (Complex.differentiableOn_dslope (closedBall_mem_nhds _ (by norm_num))).mpr (smoothDiff w)

theorem remBound (w : Bool) (x : ℂ) (hx : x ∈ sphere (0:ℂ) (1/2)) :
    ‖remPart w x‖ ≤ 96 := by
  rw [mem_sphere,dist_zero_right] at hx
  have ha := norm_sub_le (smooth w x) (smooth w 0)
  rw [← ds,norm_mul,hx] at ha
  have hb := norm_sub_le (dslope (smooth w) 0 x) (dslope (smooth w) 0 0)
  rw [← ds,norm_mul,hx,dslope_same] at hb
  unfold remPart
  linarith only [ha,hb,smoothBound w hx.le,smoothBound (x:=0) w (by norm_num),derivBound w]

def regular (w : Bool) (R : ℝ) :=
  let v := nodes 8 R 0
  Lagrange.interpolate univ v (remPart w ∘ v)

theorem regularError {R : ℝ} (hr : 1 ≤ R) (w : Bool) (hx : ‖x‖ ≤ 1/(16*R)) :
    ‖(regular w R).eval x - remPart w x‖ ≤ 192*(1/(2*R))^94 := by
  have hp : 0 < R := by linarith
  let r := 1/(16*R)
  have he : mesh 8 R = r := by unfold mesh r; field_simp; ring
  have h1 : 0 < r := by unfold r; positivity
  have h2 : r ≤ 1/16 := div_le_div₀ (by norm_num) le_rfl (by norm_num) (by linarith)
  have hi : Function.Injective (nodes 8 R 0) := by
    intro i j h
    exact Wide.distinct (mul_left_cancel₀ (by rw [he]; exact_mod_cast h1.ne' : (mesh 8 R:ℂ) ≠ 0)
      (add_left_cancel h))
  have hv (i) : dist (nodes 8 R 0 i) 0 ≤ r := by
    unfold nodes
    rw [zero_add,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,he,abs_of_pos h1]
    exact mul_le_of_le_one_right h1.le (Wide.inside _)
  have hd : 0 < 1/2-r := by linarith
  have ht : 2*r/(1/2-r) ≤ 1/(2*R) := by
    rw [div_le_div_iff₀ hd (by positivity)]
    have hh : r*(16*R) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith
  refine (contour _ (remDiff w) (by norm_num) (remBound w) hi h1.le (by linarith)
    (by simpa [r] using hx : dist x 0 ≤ r) hv).trans ?_
  have hi' : (1/2-r)⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ hd).mpr (by linarith)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (by positivity) ht 94)
    (mul_le_mul_of_nonneg_right hi' (by norm_num : (0:ℝ) ≤ 96)) (by positivity)
      (by positivity)) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  ring

theorem degreeRegular (w : Bool) {R : ℝ} (hr : 1 ≤ R) : (regular w R).natDegree < 94 := by
  have hp : 0 < R := by linarith
  have hi : Function.Injective (nodes 8 R 0) := by
    intro i j h
    have hh : 0 < mesh 8 R := by unfold mesh; positivity
    exact Wide.distinct (mul_left_cancel₀ (by exact_mod_cast hh.ne' : (mesh 8 R:ℂ) ≠ 0)
      (add_left_cancel h))
  have hd : (regular w R).degree < (94:WithBot ℕ) := by
    simpa [regular] using Lagrange.degree_interpolate_lt (remPart w ∘ nodes 8 R 0) (s := univ) hi.injOn
  by_cases h : regular w R = 0
  · simp [h]
  exact (natDegree_lt_iff_degree_lt h).mpr hd

def lin (a b : ℂ) := C a + C b * Polynomial.X
def rowPoly (w : Bool) (R : ℝ) (α β c e : ℂ) :=
  lin c e * (regular w R).comp (lin α β)
def powers (j : ℕ) : ℕ → ℂ
  | 0 => 0
  | n+1 => powers j n + (n:ℂ)^j

theorem powerEq (j n : ℕ) : powers j n = ∑ i ∈ range n, (i:ℂ)^j := by
  induction n with
  | zero => simp [powers]
  | succ n ih => rw [powers,ih,sum_range_succ]

def regRead (w : Bool) (R : ℝ) (α β c e : ℂ) (n : ℕ) :=
  ∑ j ∈ range 95, (rowPoly w R α β c e).coeff j * powers j (n+1)

theorem readPoly (w : Bool) {R : ℝ} (hr : 1 ≤ R) (α β c e : ℂ) (n : ℕ) :
    regRead w R α β c e n =
    ∑ i ∈ range (n+1), (c+e*i) * (regular w R).eval (α+β*(i:ℂ)) := by
  have ha (a b : ℂ) : (lin a b).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hd : (rowPoly w R α β c e).natDegree < 95 := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_comp]
    have hb := Nat.mul_le_mul (Nat.le_of_lt_succ (degreeRegular w hr)) (ha α β)
    have hc := ha c e
    omega
  unfold regRead
  simp_rw [powerEq,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← eval_eq_sum_range' hd]
  simp [rowPoly,eval_comp,lin]
end Rectangles.Analysis.Line
