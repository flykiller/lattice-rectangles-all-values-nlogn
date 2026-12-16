import Poisson

noncomputable section
namespace Rectangles.Analysis
open Finset Real Window

def turns (N s j : ℕ) : ℝ := (s : ℝ)*j / grid N
def centered (N s j : ℕ) : ℝ := turns N s j - round (turns N s j)
def height (N : ℕ) : ℝ := 2*π*(2*precision N+5)/(9*grid N)
def argPoint (N s j : ℕ) : ℂ :=
  ↑(π * centered N s j) + ↑((j:ℝ)*height N/2) * Complex.I

theorem pointExp (N s j : ℕ) :
    point N s ^ j = phase (argPoint N s j)^2 := by
  have he : (rad N : ℂ) = Complex.exp (-(height N : ℂ)) := by
    rw [← Complex.ofReal_neg,← Complex.ofReal_exp]
    unfold rad radius height
    congr 2
    ring
  rw [point,he,root,phase,← Complex.exp_nat_mul,← Complex.exp_add,← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul]
  let q := round (turns N s j)
  have heq : (j : ℂ) * (-(height N : ℂ) +
        s * (2 * ↑π * Complex.I / grid N)) =
      (↑(2:ℕ) : ℂ) * (argPoint N s j * Complex.I) +
        q * (2 * ↑π * Complex.I) := by
    unfold argPoint centered
    unfold q
    unfold turns
    push_cast
    rw [add_mul _ (_*Complex.I) Complex.I,mul_assoc _ Complex.I Complex.I,Complex.I_mul_I]
    ring
  rw [heq,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

def active (N s j : ℕ) := |π * centered N s j| ≤ angle N
noncomputable instance (N s j : ℕ) : Decidable (active N s j) := by unfold active; infer_instance

def decay (N : ℕ) := 4 * exp 7 * (N : ℝ)^(-alpha (ratio N))

theorem offGrid {N s j : ℕ} (hN : 2^256 ≤ N) (ha : ¬ active N s j) :
    ‖dVal N (point N s) j‖ ≤ decay N * Nat.sqrt N ∧
    ‖dDot N (point N s) j‖ ≤ decay N * (Nat.sqrt N : ℝ)^2 := by
  have hr : (argPoint N s j).re = π * centered N s j := by simp [argPoint]
  have hi : 0 ≤ (argPoint N s j).im := by simp [argPoint]; unfold height; positivity
  have h1 : angle N ≤ |(argPoint N s j).re| := by rw [hr]; exact le_of_not_ge ha
  have h2 : |(argPoint N s j).re| ≤ π/2 := by
    rw [hr,abs_mul,abs_of_pos pi_pos]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round _) pi_pos.le).trans_eq (by ring)
  obtain ⟨hl,hu⟩ := equation12 N hN _ h1 h2 hi
  rw [dVal,dDot,pointExp]
  unfold decay
  exact ⟨hl.trans_eq (by ring),hu.trans ((le_mul_of_one_le_left
    (by positivity) (show (1:ℝ) ≤ 2 by norm_num)).trans_eq (by ring))⟩

def col (N s b : ℕ) :=
  let u := point N s^b
  decay N * (Nat.sqrt N : ℝ)^2 *
    ((Nat.sqrt N : ℝ) * (1+‖geom u‖) + ‖moment u‖)

theorem colPos (N s b : ℕ) : 0 ≤ col N s b := by
  unfold col decay
  dsimp only
  positivity

theorem leftBound {N s j : ℕ} (hN : 2^256 ≤ N) (ha : ¬ active N s j)
    (w : Bool) (b : ℕ) (hb : b ∈ leftSet (Nat.sqrt N) j) :
    ‖leftTerm N w (point N s) j b‖ ≤ col N s b := by
  obtain ⟨hd,ht⟩ := offGrid hN ha
  have hk : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hc : 0 ≤ decay N := by unfold decay; positivity
  have hj : j ≤ Nat.sqrt N := by by_contra h; simp [leftSet,h] at hb
  simp only [leftSet,ite_eq_left hj,mem_Icc] at hb
  have he : ‖(j:ℂ)-b‖ ≤ Nat.sqrt N := by
    rw [← Nat.cast_sub (by omega : b ≤ j),Complex.norm_natCast]
    exact_mod_cast (show j-b ≤ Nat.sqrt N by omega)
  cases w
  · simp only [leftTerm,Bool.false_eq_true,ite_false,norm_mul,col]
    refine (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans ?_
    have h1 : decay N * Nat.sqrt N ≤ decay N * (Nat.sqrt N : ℝ)^2 := by exact mul_le_mul_of_nonneg_left (by nlinarith only [hk]) hc
    apply mul_le_mul h1 _ (by positivity) (by positivity)
    refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _))
    exact le_trans (le_add_of_nonneg_left zero_le_one) (le_mul_of_one_le_left (by positivity) hk)
  · simp only [leftTerm,ite_true,norm_mul,col]
    refine (mul_le_mul he (norm_sub_le _ _) (norm_nonneg _) (by positivity)).trans ?_
    rw [norm_mul,norm_mul]
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) (Nat.cast_nonneg _)).trans ?_
    ring_nf
    linarith only [show 0 ≤ decay N * (Nat.sqrt N : ℝ)^3 by positivity]

theorem rightBound {N s j : ℕ} (hN : 2^256 ≤ N) (ha : ¬ active N s j)
    (w : Bool) (b : ℕ) (hb : b ∈ rightSet (Nat.sqrt N) j) :
    ‖rightTerm N w (point N s) j b‖ ≤ col N s b := by
  obtain ⟨hd,_⟩ := offGrid hN ha
  have hk : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hc : 0 ≤ decay N := by unfold decay; positivity
  simp only [rightSet,mem_Icc] at hb
  have he : ‖(j:ℂ)-2*b‖ ≤ Nat.sqrt N := by
    rw [← show ((2*b : ℕ) : ℂ) = 2*b by push_cast; rfl,
      ← Nat.cast_sub (by omega : 2*b ≤ j),Complex.norm_natCast]
    exact_mod_cast (show j-2*b ≤ Nat.sqrt N by omega)
  cases w
  · simp only [rightTerm,Bool.false_eq_true,ite_false,norm_neg,norm_mul,col]
    refine (mul_le_mul hd (norm_add_le _ _) (norm_nonneg _) (by positivity)).trans ?_
    rw [norm_one]
    have h1 : decay N * Nat.sqrt N ≤ decay N * (Nat.sqrt N : ℝ)^2 := by exact mul_le_mul_of_nonneg_left (by nlinarith only [hk]) hc
    apply mul_le_mul h1 _ (by positivity) (by positivity)
    exact (le_mul_of_one_le_left (by positivity) hk).trans (le_add_of_nonneg_right (norm_nonneg _))
  · simp only [rightTerm,ite_true,norm_mul,col]
    refine (mul_le_mul he (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (by positivity)
      (by positivity)).trans ?_
    rw [show ∀ x : ℝ, (Nat.sqrt N:ℝ)*(decay N*Nat.sqrt N*x) =
      decay N*(Nat.sqrt N:ℝ)^2*x by intro x; ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

def sparse (N : ℕ) (w : Bool) (s : ℕ) :=
  ∑ j ∈ (indices (Nat.sqrt N)).filter (active N s), query N w (point N s) j
def sparseData (N s : ℕ) := pack (sparse N false s) (sparse N true s)

theorem queryBound {N s j : ℕ} (hN : 2^256 ≤ N) (ha : ¬ active N s j) (w : Bool) :
    ‖query N w (point N s) j‖ ≤ 2 * ∑ b ∈ Icc 1 (Nat.sqrt N), col N s b := by
  rw [queryEq N (by omega),two_mul]
  apply norm_add_le_of_le
  · have hs : leftSet (Nat.sqrt N) j ⊆ Icc 1 (Nat.sqrt N) := by
      intro b hb
      by_cases hj : j ≤ Nat.sqrt N
      · simp only [leftSet,ite_eq_left hj,mem_Icc] at *
        omega
      · simp [leftSet,hj] at hb
    exact (norm_sum_le _ _).trans ((sum_le_sum (leftBound hN ha w)).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun b _ _ => colPos N s b)))
  · have hs : rightSet (Nat.sqrt N) j ⊆ Icc 1 (Nat.sqrt N) := by
      intro b hb
      simp only [rightSet,mem_Icc] at *
      omega
    exact (norm_sum_le _ _).trans ((sum_le_sum (rightBound hN ha w)).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun b _ _ => colPos N s b)))

theorem sparseBound {N : ℕ} (hN : 2^256 ≤ N) (s : ℕ) (w : Bool) :
    ‖sparse N w s - values N w s‖ ≤
      4*(Nat.sqrt N : ℝ) * ∑ b ∈ Icc 1 (Nat.sqrt N), col N s b := by
  let B := ∑ b ∈ Icc 1 (Nat.sqrt N), col N s b
  have hb : 0 ≤ B := sum_nonneg fun b _ => colPos N s b
  rw [sparse,values,sum_filter,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ indices (Nat.sqrt N), 2*B := by
      apply sum_le_sum
      intro j _
      by_cases hj : active N s j
      · simp only [ite_eq_left hj,sub_self,norm_zero]; positivity
      · rw [ite_eq_right hj,zero_sub,norm_neg]
        exact queryBound hN hj w
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,indices,Nat.card_Ico]
      have he : ((2*Nat.sqrt N-1 : ℕ) : ℝ) ≤ 2*Nat.sqrt N := by
        exact_mod_cast Nat.sub_le (2*Nat.sqrt N) 1
      exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2*B)).trans_eq (by unfold B; ring)

theorem packSparseBound {N : ℕ} (hN : 2^256 ≤ N) (s : ℕ) :
    ‖sparseData N s - data N s‖ ≤
      8*(Nat.sqrt N : ℝ) * ∑ b ∈ Icc 1 (Nat.sqrt N), col N s b := by
  rw [sparseData,data,pack,pack,add_sub_add_comm,← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  exact (add_le_add (sparseBound hN s false) (sparseBound hN s true)).trans_eq (by ring)
#print axioms packSparseBound
end Rectangles.Analysis
