import LeafMesh
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
def leafTerm (N : ℕ) (k : LeafKey) (w : Bool) (i : ℕ) :=
  term w (residual N k i) (leafG N) (π*(basePoint N k i).im)
def leafPoly (N : ℕ) (k : LeafKey) (w : Bool) (i : ℕ) :=
  Lagrange.interpolate univ Wide.fixed (leafTerm N k w i ∘ Wide.fixed)

theorem leafDegree (N : ℕ) (k : LeafKey) (w : Bool) (i : ℕ) :
    (leafPoly N k w i).natDegree < 94 := by
  have hd : (leafPoly N k w i).degree < (94:WithBot ℕ) := by
    simpa [leafPoly] using Lagrange.degree_interpolate_lt (leafTerm N k w i ∘ Wide.fixed) (s := univ) Wide.distinct.injOn
  by_cases h : leafPoly N k w i = 0
  · simp [h]
  exact (Polynomial.natDegree_lt_iff_degree_lt h).mpr hd

theorem leafExact (N s l i : ℕ) (w : Bool) :
    leafTerm N (leafKey N s l) w i (queryZ N s l i) = source N s w (l+i) := by
  let k := leafKey N s l
  let a := basePoint N k i
  have he : Far.arg (residual N k i) (leafG N) (π*a.im) (queryZ N s l i) =
      (π:ℂ)*(phaseRate N s*((l+i:ℕ):ℂ)-liftLeaf N s l i) := by
    rw [← leafIdentity,Far.arg,residual]
    push_cast
    linear_combination (π:ℂ)*Complex.re_add_im (basePoint N (leafKey N s l) i)
  unfold leafTerm term source
  rw [← phaseEq N s (l+i) (liftLeaf N s l i),Far.wave,Window.phase,← Complex.exp_nat_mul,he]
  have ht : ((2:ℕ):ℂ)*((π:ℂ)*(phaseRate N s*((l+i:ℕ):ℂ)-liftLeaf N s l i)*Complex.I) =
      phaseAt N s (l+i) (liftLeaf N s l i) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,phaseRate,phaseAt,angle,turns] <;>
      field_simp [Real.pi_ne_zero]
  rw [ht]

theorem leafAllowance (hn : 2^32 ≤ N) (s : ℕ) (w : Bool) :
    budgetCell (8*growthR N) (leafH N) w ≤ tolerance N s/N.sqrt := by
  have hN : 2 ≤ N := by omega
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hr' : 0 < growthR N := by unfold growthR; positivity
  let H := leafH N
  have hp := hPositive N
  have hc : H⁻¹ ≤ 4*N := by
    unfold H leafH
    rw [inv_div,div_one,← radEq]
    have h := (scaleFacts hn).1
    unfold baseScale at h
    exact_mod_cast (show 512*rad N^2 ≤ 4*N by have := Nat.sqrt_le_self N; omega)
  apply (le_div_iff₀ (by positivity : 0 < (N.sqrt:ℝ))).mpr
  rw [mul_comm]
  have he := sufficient hN s H hp hc w
  rw [demand,div_le_iff₀ (tolPos N s)] at he
  have ha : 0 ≤ capF w H := by unfold capF; split <;> positivity
  have hh := le_refl (2*(N.sqrt:ℝ)*capF w H)
  change N.sqrt * budgetCell (8*growthR N) H w ≤ tolerance N s
  rw [budgetCell,show (4:ℝ)/(8*growthR N) = (2*growthR N)⁻¹ by field_simp; ring,inv_pow]
  let a := (2*growthR N)^94
  change (N.sqrt:ℝ)*(2*a⁻¹*capF w H) ≤ _
  rw [show (N.sqrt:ℝ)*(2*a⁻¹*capF w H) = 2*N.sqrt*capF w H/a by ring,div_le_iff₀ (by unfold a; positivity)]
  exact (hh.trans he).trans_eq (mul_comm _ _)
theorem leafError (hn : 2^32 ≤ N) (hi : i ≤ leafM N)
    (hf : ¬poleDigit N (leafKey N s l) i) (w : Bool) :
    ‖(leafPoly N (leafKey N s l) w i).eval (queryZ N s l i) - source N s w (l+i)‖ ≤
      tolerance N s/N.sqrt := by
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hr' : 0 < growthR N := by linarith
  have hs : Sep (leafH N) (residual N (leafKey N s l) i) (leafG N) (8*growthR N) := by
    refine ⟨hPositive _,abs_sub_round _,le_of_not_ge hf,?_⟩
    rw [abs_of_pos (gPositive N),leafG]
    exact le_of_eq (by field_simp; ring)
  rw [← leafExact]
  exact (Wide.farBound hs _ w (by linarith) (queryInside hi s l)).trans (leafAllowance hn s w)

end Rectangles.Analysis.Line
