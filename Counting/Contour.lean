import Merge
noncomputable section
namespace Rectangles.Analysis.Far
open Metric Polynomial Finset Complex
open scoped Classical
variable {d : ℕ} {v : Fin (d+1) → ℂ} {x z c : ℂ} {r R M : ℝ}
def nod (v : Fin (d+1) → ℂ) (x : ℂ) := (Lagrange.nodal univ v).eval x
def basisAt (v : Fin (d+1) → ℂ) (x : ℂ) (i : Fin (d+1)) := (Lagrange.basis univ v i).eval x

theorem unity (hv : Function.Injective v) (hx : ∀ i, x ≠ v i) :
    nod v x * ∑ i, Lagrange.nodalWeight univ v i * (x - v i)⁻¹ = 1 := by
  simpa only [Pi.one_apply,mul_one,Lagrange.interpolate_one hv.injOn univ_nonempty,
    eval_one,nod] using (Lagrange.eval_interpolate_not_at_node (v := v) (s := univ)
      (x := x) 1 (fun i _ => hx i)).symm

theorem kernel (hv : Function.Injective v) (hx : ∀ i, x ≠ v i)
    (hz : ∀ i, z ≠ v i) (hne : z ≠ x) (a : ℂ) :
    (z-x)⁻¹*a - ∑ i, basisAt v x i * ((z-v i)⁻¹*a) =
    nod v x / nod v z * ((z-x)⁻¹*a) := by
  let w := Lagrange.nodalWeight univ v
  have hn : nod v z ≠ 0 := left_ne_zero_of_mul_eq_one (unity hv hz)
  have he : ∑ i, basisAt v x i * ((z-v i)⁻¹*a) =
      nod v x * ((∑ i, w i * (x-v i)⁻¹) - (∑ i, w i * (z-v i)⁻¹)) * ((z-x)⁻¹*a) := by
    rw [← sum_sub_distrib,mul_sum,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [basisAt,Lagrange.eval_basis_not_at_node hi (hx i)]
    change nod v x * (w i * _) * _ = _
    have h1 := sub_ne_zero.mpr (hx i)
    have h2 := sub_ne_zero.mpr (hz i)
    have h3 := sub_ne_zero.mpr hne
    field_simp
    ring
  have hz' : (∑ i, w i * (z-v i)⁻¹) = (nod v z)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right (unity hv hz)
  rw [he,hz',mul_sub,show nod v x * (∑ i, w i * (x-v i)⁻¹) = 1 from unity hv hx]
  ring

theorem integralSum (s : Finset (Fin (d+1))) (f : Fin (d+1) → ℂ → ℂ)
    (h : ∀ i, CircleIntegrable (f i) c R) :
    CircleIntegrable (fun z => ∑ i ∈ s, f i z) c R ∧
    (∮ z in C(c,R), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c,R), f i z := by
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral,CircleIntegrable]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact ⟨(h i).add ih.1,by rw [circleIntegral.integral_add (h i) ih.1,ih.2]⟩

theorem nodBound (hr : 0 ≤ r) (hrR : r < R) (hx : dist x c ≤ r)
    (hz : dist z c = R) (hs : ∀ i, dist (v i) c ≤ r) :
    ‖nod v x / nod v z‖ ≤ (2*r/(R-r))^(d+1) := by
  rw [nod,nod,Lagrange.eval_nodal,Lagrange.eval_nodal,← prod_div_distrib,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (g := fun _ => 2*r/(R-r)) ?_).trans_eq (by simp [div_pow])
  intro i _
  rw [norm_div,← dist_eq_norm,← dist_eq_norm]
  have h := dist_triangle z (v i) c
  have h' := dist_triangle_right x (v i) c
  have hp : 0 < R-r := by linarith
  exact div_le_div₀ (by positivity) (by linarith [hs i]) hp (by linarith [hs i])

private theorem curveBound {f : ℂ → ℂ} {B : ℝ} (hR : 0 ≤ R)
    (hf : ∀ z ∈ sphere c R, ‖f z‖ ≤ B) :
    ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (∮ z in C(c,R), f z)‖ ≤ R*B := by
  simpa only [smul_eq_mul] using
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR hf

set_option maxHeartbeats 550000 in
theorem contour (F : ℂ → ℂ) (hf : DifferentiableOn ℂ F (closedBall c R))
    (hM : 0 ≤ M) (hF : ∀ z ∈ sphere c R, ‖F z‖ ≤ M)
    (hv : Function.Injective v) (hr : 0 ≤ r) (hrR : r < R) (hx : dist x c ≤ r)
    (hs : ∀ i, dist (v i) c ≤ r) :
    ‖(Lagrange.interpolate univ v (F ∘ v)).eval x - F x‖ ≤
      R*((2*r/(R-r))^(d+1) * ((R-r)⁻¹*M)) := by
  have hp : 0 < R-r := by linarith
  have hR : 0 < R := by linarith
  by_cases h : ∃ i, x = v i
  · obtain ⟨i,rfl⟩ := h
    rw [Lagrange.eval_interpolate_at_node _ hv.injOn (mem_univ i),Function.comp_apply,sub_self,norm_zero]
    positivity
  push Not at h
  let k := fun (y z : ℂ) => (z-y)⁻¹ * F z
  let g := fun i z => basisAt v x i * k (v i) z
  let a := (2 * (Real.pi : ℂ) * I)⁻¹
  have ne {y z : ℂ} (hy : dist y c ≤ r) (hz : z ∈ sphere c R) : z ≠ y := by
    intro he
    rw [mem_sphere,he] at hz
    linarith
  have cont {y : ℂ} (hy : dist y c ≤ r) : ContinuousOn (k y) (sphere c R) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ (fun _ hz =>
      sub_ne_zero.mpr (ne hy hz))).mul (hf.continuousOn.mono sphere_subset_closedBall)
  have cau {y : ℂ} (hy : dist y c ≤ r) : a * (∮ z in C(c,R), k y z) = F y := by
    have hc : DiffContOnCl ℂ F (ball c R) :=
      DifferentiableOn.diffContOnCl (by rw [closure_ball c hR.ne']; exact hf)
    simpa only [smul_eq_mul,k,a] using
      hc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball.mpr (hy.trans_lt hrR))
  have hg (i) : CircleIntegrable (g i) c R :=
    ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul (cont (hs i)))
  obtain ⟨ha,hb⟩ := integralSum univ g hg
  have he : a * (∮ z in C(c,R), k x z - ∑ i, g i z) =
      F x - (Lagrange.interpolate univ v (F ∘ v)).eval x := by
    rw [circleIntegral.integral_sub (ContinuousOn.circleIntegrable hR.le (cont hx)) ha,
      mul_sub,cau hx,hb,mul_sum,Lagrange.interpolate_apply,eval_finsetSum]
    congr 1
    apply sum_congr rfl
    intro i _
    unfold g
    rw [circleIntegral.integral_const_mul,mul_left_comm,cau (hs i),eval_mul,eval_C]
    exact mul_comm _ _
  rw [norm_sub_rev,← he]
  refine curveBound (f := fun z => k x z - ∑ i, g i z) (c:=c) hR.le ?_
  intro z hz
  change ‖(z-x)⁻¹*F z - ∑ i, basisAt v x i * ((z-v i)⁻¹*F z)‖ ≤ _
  rw [kernel hv h (fun i => ne (hs i) hz) (ne hx hz),norm_mul,norm_mul,norm_inv,← dist_eq_norm]
  have hz' := mem_sphere.mp hz
  have hh : R-r ≤ dist z x := by linarith [dist_triangle z x c]
  exact mul_le_mul (nodBound hr hrR hx hz' hs)
    (mul_le_mul (inv_anti₀ hp hh) (hF z hz) (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)
end Rectangles.Analysis.Far
