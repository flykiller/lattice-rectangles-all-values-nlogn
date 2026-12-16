import MatrixPairs

namespace Rectangles.Analysis.Digits.Fast.Catalogue.Mass
open Line Finset Polynomial
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

noncomputable def alt (t : J) : ℚ[X] :=
  C ((radius t:ℚ)^2) - C ((base:ℚ)^2) * Polynomial.X^2

noncomputable def pos (t : J) : ℚ[X] :=
  C ((radius t:ℚ)^2) + C ((base:ℚ)^2) * Polynomial.X

def Rel (P Q : ℚ[X]) :=
  ∀ j : ℕ, P.coeff (2*j+1) = 0 ∧ P.coeff (2*j) = (-1)^j*Q.coeff j ∧ 0 ≤ Q.coeff j

theorem relOne : Rel 1 1 := by
  intro j
  cases j <;> simp [coeff_one]

theorem relMul (t : J) {P Q : ℚ[X]} (h : Rel P Q) : Rel (alt t * P) (pos t * Q) := by
  intro j
  simp only [alt,pos,sub_mul,add_mul,mul_assoc,coeff_sub,coeff_add,coeff_C_mul,
    coeff_X_pow_mul']
  rcases j with _|k
  · have hh := h 0
    simp only [Nat.mul_zero,zero_add,pow_zero,one_mul] at hh
    simp [hh.1,hh.2.1]
    exact mul_nonneg (sq_nonneg _) hh.2.2
  · obtain ⟨ho,he,hp⟩ := h (k+1)
    obtain ⟨hi,hj,hq⟩ := h k
    simp only [ho,he,ite_eq_left (show 2 ≤ 2*(k+1)+1 by omega),
      ite_eq_left (show 2 ≤ 2*(k+1) by omega),show 2*(k+1)+1-2 = 2*k+1 by omega,
      show 2*(k+1)-2 = 2*k by omega,hi,hj,coeff_X_mul,pow_succ (-1:ℚ) k]
    refine ⟨by ring, by ring, ?_⟩
    exact add_nonneg (mul_nonneg (sq_nonneg _) hp) (mul_nonneg (sq_nonneg _) hq)

theorem relProd (s : Finset J) : Rel (∏ t ∈ s, alt t) (∏ t ∈ s, pos t) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using relOne
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact relMul _ ih

theorem posDegree (s : Finset J) : (∏ t ∈ s, pos t).natDegree ≤ s.card := by
  refine (natDegree_prod_le s pos).trans ?_
  have h (t : J) : (pos t).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using sum_le_sum (s:=s) (fun t _ => h t)
end Rectangles.Analysis.Digits.Fast.Catalogue.Mass
