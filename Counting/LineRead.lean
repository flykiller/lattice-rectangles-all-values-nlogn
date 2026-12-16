import LineRegular
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset
def value (w : Bool) (α β c e : ℂ) (n : ℕ) :=
  ∑ i ∈ range (n+1), (c+e*i)*kernel w (α+β*i)
def lookup (w : Bool) (R : ℝ) (α β c e : ℂ) (n : ℕ) :=
  smooth w 0 * lineRead R α β c e 2 n +
  deriv (smooth w) 0 * lineRead R α β c e 1 n +
  regRead w R α β c e n

theorem lookupError {R η : ℝ} (hr : 1 ≤ R) (hη : 0 < η) (w : Bool)
    (α β c e : ℂ) (hβ : β ≠ 0) (n : ℕ)
    (hw : ∀ i : ℕ, i ≤ n → ‖c+e*i‖ ≤ 1)
    (hp : ∀ i : ℕ, i ≤ n → η ≤ ‖α+β*i‖)
    (hu : ∀ i : ℕ, i ≤ n → ‖α+β*i‖ ≤ 1/(16*R)) :
    ‖lookup w R α β c e n - value w α β c e n‖ ≤
      ((n:ℝ)+1)*(192 + 16*(2/η)^2 + 32*(2/η)) * (1/(2*R))^94 := by
  let f := fun i : ℕ => (c+e*i)*remPart w (α+β*i)
  have he : value w α β c e n = smooth w 0 * lineSum α β c e 2 n +
      deriv (smooth w) 0 * lineSum α β c e 1 n + ∑ i ∈ range (n+1), f i := by
    rw [value,lineSum,lineSum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hh := hp i (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [restore w (norm_pos_iff.mp (hη.trans_le hh))]
    unfold f atIndex
    ring
  have hg : ‖regRead w R α β c e n - ∑ i ∈ range (n+1), f i‖ ≤
      ((n:ℝ)+1)*(192*(1/(2*R))^94) := by
    rw [readPoly w hr,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 192*(1/(2*R))^94) ?_).trans_eq (by simp))
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold f
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw i hi')).trans (regularError hr w (hu i hi'))
  have hx (a : ℂ) (d : ℕ) (C : ℝ) (ha : ‖a‖ ≤ C) :
      ‖a * lineRead R α β c e d n - a * lineSum α β c e d n‖ ≤
      C*(2*(1/(2*R))^94 * (n*(2/η)^d)) := by
    rw [← mul_sub,norm_mul]
    exact mul_le_mul ha (lineError hr hη α β c e hβ d n hw hp) (norm_nonneg _) ((norm_nonneg _).trans ha)
  rw [lookup,he,add_sub_add_comm,add_sub_add_comm]
  refine (norm_add_le_of_le (norm_add_le_of_le (hx _ 2 8 (smoothBound w (by norm_num)))
    (hx _ 1 16 (derivBound w))) hg).trans ?_
  have h : 0 < R := by linarith
  linarith only [show (0:ℝ) ≤ (16*(2/η)^2 + 32*(2/η))*(1/(2*R))^94 by positivity]

theorem lookupBudget {N : ℕ} (hN : 2 ≤ N) (s : ℕ) (w : Bool)
    (α β c e : ℂ) (hβ : β ≠ 0) (n : ℕ)
    (hw : ∀ i : ℕ, i ≤ n → ‖c+e*i‖ ≤ 1)
    (hp : ∀ i : ℕ, i ≤ n → 1/(N:ℝ) ≤ ‖α+β*i‖)
    (hu : ∀ i : ℕ, i ≤ n → ‖α+β*i‖ ≤ 1/(16*growthR N)) :
    ‖lookup w (growthR N) α β c e n - value w α β c e n‖ ≤
      ((n:ℝ)+1)*(tolerance N s / N.sqrt) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : 0 < (N:ℝ) := by linarith
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hr' : 0 < growthR N := by linarith
  have he := sufficient hN s (4*N:ℝ)⁻¹ (by positivity) (by rw [inv_inv]) true
  rw [demand,div_le_iff₀ (tolPos N s)] at he
  have hx : capF true (4*N:ℝ)⁻¹ = 192*(N:ℝ)^2 := by
    change 12 / ((4*N:ℝ)⁻¹)^2 = _
    rw [inv_pow,div_inv_eq_mul]; ring
  rw [hx] at he
  refine (lookupError hr (by positivity : 0 < 1/(N:ℝ)) w α β c e hβ n hw hp hu).trans ?_
  rw [mul_assoc,one_div (2*growthR N),inv_pow,← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity),div_div_eq_mul_div,div_one]
  refine le_trans ?_ (he.trans_eq (mul_comm _ _))
  have hh : 192+16*(2*N:ℝ)^2+32*(2*N:ℝ) ≤ 384*(N:ℝ)^2 := by nlinarith only [hn]
  exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N.sqrt)).trans_eq (by ring)

#print axioms lookupBudget
end Rectangles.Analysis.Line
