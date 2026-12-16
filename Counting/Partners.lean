import Unity
noncomputable section
namespace Rectangles.Analysis.Poles
open Finset
open scoped Classical

variable {j : ℕ} {r : ℂ}

theorem ratioPow (hj : 0 < j) {u : ℂ} (hu : u ∈ roots j) (r : ℂ) :
    (r/u)^j = r^j := by rw [div_pow,(rootMem hj _).mp hu,div_one]

theorem regularPartner (hj : 0 < j) (hr : r^j ≠ 1) :
    (∑ u ∈ roots j, geom (r/u)) = j * geom (r^j) ∧
    (∑ u ∈ roots j, moment (r/u)) = (j:ℂ)^2 * moment (r^j) := by
  have he (u : ℂ) (hu : u ∈ roots j) : r/u ≠ 1 :=
    fun e => hr (by rw [← ratioPow hj hu r,e,one_pow])
  have e0 := rootRow hj 0 r
  have e1 := rootRow hj 1 r
  rw [sum_congr rfl (fun u hu => (regularRows (he u hu) j).1.trans
    (by rw [ratioPow hj hu] : geom (r/u) * (1-(r/u)^j) = geom (r/u) * (1-r^j))),
    ← sum_mul,pow_zero,one_mul] at e0
  have hx : (∑ u ∈ roots j, geom (r/u)) = j * geom (r^j) := by
    unfold geom at e0 ⊢
    rw [← mul_div_assoc,eq_div_iff (sub_ne_zero.mpr hr.symm)]
    exact e0.trans (mul_comm _ _)
  have he1 (u : ℂ) (hu : u ∈ roots j) :
      rowPower 1 j (r/u) = moment (r/u)*(1-r^j) - j*r^j*geom (r/u) := by
    rw [(regularRows (he u hu) j).2.1,ratioPow hj hu]
  rw [sum_congr rfl he1,sum_sub_distrib,← sum_mul,← mul_sum,hx,pow_one] at e1
  refine ⟨hx,?_⟩
  rw [geom] at e1
  have hn := sub_ne_zero.mpr hr.symm
  field_simp at e1
  rw [moment,← mul_div_assoc,eq_div_iff (pow_ne_zero 2 hn)]
  linear_combination e1

theorem singularPartner (hj : 0 < j) (hr : r^j = 1) :
    (∑ u ∈ roots j, geom (r/u)) = (1-(j:ℂ))/2 ∧
    (∑ u ∈ roots j, moment (r/u)) = (1-(j:ℂ)^2)/12 := by
  have hm := (rootMem hj r).mpr hr
  have hz := rootNZ hj hm
  have hjc : (j:ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have he1 (u : ℂ) (hu : u ∈ roots j) : rowPower 1 j (r/u) =
      (if u = r then (j:ℂ)*(j+1)/2 else 0) - j*geom (r/u) := by
    by_cases h : u = r
    · subst u; simp [div_self hz,(singularRows j).2.1,geom]
    · have h' : r/u ≠ 1 := fun e => h ((div_eq_one_iff_eq (rootNZ hj hu)).mp e).symm
      rw [(regularRows h' j).2.1,ratioPow hj hu,hr,ite_eq_right h]
      ring
  have he2 (u : ℂ) (hu : u ∈ roots j) : rowPower 2 j (r/u) =
      (if u = r then (j:ℂ)*(j+1)*(2*j+1)/6 else 0) -
        (2*j*moment (r/u) + (j:ℂ)^2*geom (r/u)) := by
    by_cases h : u = r
    · subst u; simp [div_self hz,(singularRows j).2.2,geom,moment]
    · have h' : r/u ≠ 1 := fun e => h ((div_eq_one_iff_eq (rootNZ hj hu)).mp e).symm
      rw [(regularRows h' j).2.2,ratioPow hj hu,hr,ite_eq_right h]
      ring
  have e1 := rootRow hj 1 r
  have e2 := rootRow hj 2 r
  rw [sum_congr rfl he1,sum_sub_distrib,sum_ite_eq',ite_eq_left hm,← mul_sum,hr] at e1
  have hx : (∑ u ∈ roots j, geom (r/u)) = (1-(j:ℂ))/2 := by
    apply mul_left_cancel₀ hjc
    linear_combination -e1
  rw [sum_congr rfl he2,sum_sub_distrib,sum_ite_eq',ite_eq_left hm,
    sum_add_distrib,← mul_sum,← mul_sum,hx,hr] at e2
  refine ⟨hx,?_⟩
  apply mul_left_cancel₀ hjc
  linear_combination -e2 / 2

#print axioms regularPartner
#print axioms singularPartner
end Rectangles.Analysis.Poles
