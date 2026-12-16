import SmallSizes
noncomputable section
namespace Rectangles.Analysis.Safe
open Real Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N s j b : ℕ}

def geomCap (N b : ℕ) := (1-boosted N ^ b)⁻¹
def termCap (N b : ℕ) :=
  (Nat.sqrt N : ℝ)^2 * ((Nat.sqrt N : ℝ) * (1+geomCap N b) + geomCap N b^2)

def envelope (N : ℕ) := ∑ b ∈ Icc 1 (Nat.sqrt N), termCap N b
def scaleD (N s j : ℕ) :=
  max (‖dVal N (safePoint N s) j‖ / Nat.sqrt N)
    (‖dDot N (safePoint N s) j‖ / (Nat.sqrt N:ℝ)^2)
def guardBound (N s j : ℕ) := 2 * scaleD N s j * envelope N

theorem scalePos (N s j : ℕ) : 0 ≤ scaleD N s j :=
  le_trans (by positivity : 0 ≤ ‖dVal N (safePoint N s) j‖ / Nat.sqrt N) (le_max_left _ _)

theorem scaleBound (hN : 2 ≤ N) (s j : ℕ) :
    ‖dVal N (safePoint N s) j‖ ≤ scaleD N s j * Nat.sqrt N ∧
    ‖dDot N (safePoint N s) j‖ ≤ scaleD N s j * (Nat.sqrt N:ℝ)^2 := by
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  exact ⟨(div_le_iff₀ (by positivity)).mp (le_max_left _ _),
    (div_le_iff₀ (by positivity)).mp (le_max_right _ _)⟩

theorem radialCap (hN : 2 ≤ N) (s : ℕ) (hb : 0 < b) :
    ‖geom (safePoint N s^b)‖ ≤ geomCap N b ∧
    ‖moment (safePoint N s^b)‖ ≤ geomCap N b^2 := by
  have hm : 0 < grid N := by have := (gridBounds N hN).1; omega
  obtain ⟨hl,hu⟩ : 0 < boosted N ∧ boosted N < 1 := radiusUnit _ _ hm
  have he : ‖safePoint N s^b‖ = boosted N ^ b := by
    rw [norm_pow,safePoint,norm_mul,norm_pow,(Poles.primitiveRoot hm).norm'_eq_one hm.ne',
      one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
  have hp := pow_lt_one₀ hl.le hu hb.ne'
  have hr : 1-boosted N^b ≤ ‖1-safePoint N s^b‖ := by
    simpa only [norm_one,he] using norm_sub_norm_le (1:ℂ) (safePoint N s^b)
  have hc := inv_anti₀ (sub_pos.mpr hp) hr
  rw [geom,moment,norm_div,norm_div,norm_pow (1-safePoint N s^b),he,
    div_eq_mul_inv,div_eq_mul_inv,← inv_pow]
  exact ⟨(mul_le_of_le_one_left (by positivity) hp.le).trans hc,
    (mul_le_of_le_one_left (by positivity) hp.le).trans (pow_le_pow_left₀ (by positivity) hc 2)⟩

def cell (N s j b : ℕ) :=
  let u := safePoint N s^b
  scaleD N s j * (Nat.sqrt N : ℝ)^2 *
    ((Nat.sqrt N : ℝ) * (1+‖geom u‖) + ‖moment u‖)

theorem cellPos (N s j b : ℕ) : 0 ≤ cell N s j b := by
  unfold cell; have := scalePos N s j
  dsimp only
  positivity

theorem leftCap {N s j : ℕ} (hN : 2 ≤ N)
    (w : Bool) (b : ℕ) (hb : b ∈ leftSet (Nat.sqrt N) j) :
    ‖leftTerm N w (safePoint N s) j b‖ ≤ cell N s j b := by
  obtain ⟨hd,ht⟩ := scaleBound hN s j
  have hk : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hc : 0 ≤ scaleD N s j := scalePos N s j
  have hj : j ≤ Nat.sqrt N := by by_contra h; simp [leftSet,h] at hb
  simp only [leftSet,ite_eq_left hj,mem_Icc] at hb
  have he : ‖(j:ℂ)-b‖ ≤ Nat.sqrt N := by
    rw [← Nat.cast_sub (by omega : b ≤ j),Complex.norm_natCast]
    exact_mod_cast (show j-b ≤ Nat.sqrt N by omega)
  cases w
  · simp only [leftTerm,Bool.false_eq_true,ite_false,norm_mul,cell]
    refine (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans ?_
    have h1 : scaleD N s j * Nat.sqrt N ≤ scaleD N s j * (Nat.sqrt N : ℝ)^2 := by exact mul_le_mul_of_nonneg_left (by nlinarith only [hk]) hc
    apply mul_le_mul h1 _ (by positivity) (by positivity)
    refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _))
    exact le_trans (le_add_of_nonneg_left zero_le_one) (le_mul_of_one_le_left (by positivity) hk)
  · simp only [leftTerm,ite_true,norm_mul,cell]
    refine (mul_le_mul he (norm_sub_le _ _) (norm_nonneg _) (by positivity)).trans ?_
    rw [norm_mul,norm_mul]
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) (Nat.cast_nonneg _)).trans ?_
    ring_nf
    linarith only [show 0 ≤ scaleD N s j * (Nat.sqrt N : ℝ)^3 by positivity]

theorem rightCap {N s j : ℕ} (hN : 2 ≤ N)
    (w : Bool) (b : ℕ) (hb : b ∈ rightSet (Nat.sqrt N) j) :
    ‖rightTerm N w (safePoint N s) j b‖ ≤ cell N s j b := by
  obtain ⟨hd,_⟩ := scaleBound hN s j
  have hk : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hc : 0 ≤ scaleD N s j := scalePos N s j
  simp only [rightSet,mem_Icc] at hb
  have he : ‖(j:ℂ)-2*b‖ ≤ Nat.sqrt N := by
    rw [← show ((2*b : ℕ) : ℂ) = 2*b by push_cast; rfl,
      ← Nat.cast_sub (by omega : 2*b ≤ j),Complex.norm_natCast]
    exact_mod_cast (show j-2*b ≤ Nat.sqrt N by omega)
  cases w
  · simp only [rightTerm,Bool.false_eq_true,ite_false,norm_neg,norm_mul,cell]
    refine (mul_le_mul hd (norm_add_le _ _) (norm_nonneg _) (by positivity)).trans ?_
    rw [norm_one]
    have h1 : scaleD N s j * Nat.sqrt N ≤ scaleD N s j * (Nat.sqrt N : ℝ)^2 := by exact mul_le_mul_of_nonneg_left (by nlinarith only [hk]) hc
    apply mul_le_mul h1 _ (by positivity) (by positivity)
    exact (le_mul_of_one_le_left (by positivity) hk).trans (le_add_of_nonneg_right (norm_nonneg _))
  · simp only [rightTerm,ite_true,norm_mul,cell]
    refine (mul_le_mul he (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (by positivity)
      (by positivity)).trans ?_
    rw [show ∀ x : ℝ, (Nat.sqrt N:ℝ)*(scaleD N s j*Nat.sqrt N*x) =
      scaleD N s j*(Nat.sqrt N:ℝ)^2*x by intro x; ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem queryCap {N s j : ℕ} (hN : 2 ≤ N) (w : Bool) :
    ‖query N w (safePoint N s) j‖ ≤ 2 * ∑ b ∈ Icc 1 (Nat.sqrt N), cell N s j b := by
  rw [queryEq N (by omega),two_mul]
  apply norm_add_le_of_le
  · have hs : leftSet (Nat.sqrt N) j ⊆ Icc 1 (Nat.sqrt N) := by
      intro b hb
      by_cases hj : j ≤ Nat.sqrt N
      · simp only [leftSet,ite_eq_left hj,mem_Icc] at *
        omega
      · simp [leftSet,hj] at hb
    exact (norm_sum_le _ _).trans ((sum_le_sum (leftCap hN w)).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun b _ _ => cellPos N s j b)))
  · have hs : rightSet (Nat.sqrt N) j ⊆ Icc 1 (Nat.sqrt N) := by
      intro b hb
      simp only [rightSet,mem_Icc] at *
      omega
    exact (norm_sum_le _ _).trans ((sum_le_sum (rightCap hN w)).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun b _ _ => cellPos N s j b)))

theorem guardCorrect (hN : 2 ≤ N) (s j : ℕ) (w : Bool) :
    ‖query N w (safePoint N s) j‖ ≤ guardBound N s j := by
  refine (queryCap hN w).trans ?_
  rw [guardBound,mul_assoc,envelope]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  obtain ⟨hg,hm⟩ := radialCap hN s (mem_Icc.mp hb).1
  simp only [cell,termCap,← mul_assoc]
  have := scalePos N s j
  gcongr

end Rectangles.Analysis.Safe
