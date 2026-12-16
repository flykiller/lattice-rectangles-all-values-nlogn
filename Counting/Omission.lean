import Active

noncomputable section
namespace Rectangles.Analysis
open Finset Real Counts

theorem pointNorm {N : ℕ} (hN : 2 ≤ N) (s b : ℕ) :
    ‖point N s^b‖ ≤ 1 := by
  have hm := (gridBounds N hN).1
  have hm0 : 0 < grid N := by omega
  have hp : IsPrimitiveRoot (root (grid N)) (grid N) := Complex.isPrimitiveRoot_exp _ hm0.ne'
  obtain ⟨hl,hu⟩ : 0 < rad N ∧ rad N < 1 := radiusUnit _ _ hm0
  rw [norm_pow,point,norm_mul,norm_pow,hp.norm'_eq_one hm0.ne',one_pow,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
  exact pow_le_one₀ hl.le hu.le

theorem kernelMeans {N b : ℕ} (hN : 2^256 ≤ N) (hb : 0 < b) (hb' : b ≤ Nat.sqrt N) :
    (∑ s ∈ range (grid N), ‖geom (point N s^b)‖) ≤ (grid N:ℝ)*(5 * precision N) ∧
    (∑ s ∈ range (grid N), ‖moment (point N s^b)‖) ≤ (grid N:ℝ)*(15*N*(b:ℝ)⁻¹) := by
  have hg := (gridBounds N (by omega)).1
  have hm : 0 < (grid N:ℝ) := by exact_mod_cast (show 0 < grid N by omega)
  have hp : (1:ℝ) ≤ precision N := by
    have := (large N hN).1
    exact_mod_cast (show 1 ≤ precision N by omega)
  obtain ⟨h1,h2⟩ := equation11 hN hb (by omega)
  rw [div_le_iff₀ hm,mul_comm] at h1 h2
  constructor
  · refine le_trans ?_ h1
    apply sum_le_sum
    intro s _
    rw [geom,norm_div,div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (pointNorm (by omega : 2 ≤ N) s b)
  · refine le_trans (b := ∑ s ∈ range (grid N), (‖1-point N s^b‖^2)⁻¹) ?_ (h2.trans ?_)
    · apply sum_le_sum
      intro s _
      rw [moment,norm_div,norm_pow (1-point N s^b) 2,div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (pointNorm (by omega : 2 ≤ N) s b)
    · apply mul_le_mul_of_nonneg_left _ hm.le
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (by positivity) hp)

theorem logN {N : ℕ} (hN : 0 < N) : log N ≤ precision N := by
  have he := log_le_log (by positivity : 0 < (N : ℝ))
    (by exact_mod_cast precisionBound N : (N:ℝ) ≤ 2^precision N)
  rw [log_pow] at he
  exact he.trans (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9]))

theorem harmonicK {N : ℕ} (hN : 2^256 ≤ N) : H (Nat.sqrt N) ≤ 4*precision N := by
  have hp := (large N hN).1
  have hn : 0 < N := by omega
  have hk := Nat.sqrt_pos.mpr hn
  refine (harmonicBound hk).trans ?_
  rw [log_mul (by norm_num) (by positivity)]
  have he := log_le_log (by positivity : 0 < (Nat.sqrt N:ℝ))
    (by exact_mod_cast Nat.sqrt_le_self N : (Nat.sqrt N:ℝ) ≤ N)
  have h : (256:ℝ) ≤ precision N := by exact_mod_cast hp
  linarith only [he,logN hn,h,log_two_lt_d9]

def colBudget (N b : ℕ) := (grid N : ℝ) *
  (Nat.sqrt N * (1+5*precision N) + 15*N*(b:ℝ)⁻¹)

theorem sumCol {N b : ℕ} (hN : 2^256 ≤ N) (hb : 0 < b) (hb' : b ≤ Nat.sqrt N) :
    (∑ s ∈ range (grid N), col N s b) ≤
      decay N * (Nat.sqrt N:ℝ)^2 * colBudget N b := by
  obtain ⟨h1,h2⟩ := kernelMeans hN hb hb'
  simp only [col,← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  have hc : 0 ≤ decay N := by unfold decay; positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1)
    (Nat.cast_nonneg (Nat.sqrt N))) h2).trans_eq (by unfold colBudget; ring)

theorem budgetSum {N : ℕ} (hN : 2^256 ≤ N) :
    (∑ b ∈ Icc 1 (Nat.sqrt N), colBudget N b) ≤
      (grid N : ℝ)*(66*N*precision N) := by
  simp only [colBudget,← mul_sum,sum_add_distrib,sum_const,Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h1 : (Nat.sqrt N:ℝ)*Nat.sqrt N ≤ N := by exact_mod_cast Nat.sqrt_le N
  have hp : (256:ℝ) ≤ precision N := by exact_mod_cast (large N hN).1
  have h2 := mul_le_mul_of_nonneg_left (harmonicK hN) (Nat.cast_nonneg (α := ℝ) N)
  unfold H at h2
  linarith only [mul_le_mul_of_nonneg_right h1
    (by positivity : (0:ℝ) ≤ 1+5*precision N),h2,
    mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ precision N by linarith only [hp])
      (Nat.cast_nonneg (α := ℝ) N)]

theorem meanOmission {N : ℕ} (hN : 2^256 ≤ N) :
    meanNorm (grid N) (fun s => sparseData N s - data N s) ≤
      528 * decay N * (Nat.sqrt N:ℝ)^3 * N * precision N := by
  have hg := (gridBounds N (by omega)).1
  have hm : 0 < (grid N:ℝ) := by exact_mod_cast (show 0 < grid N by omega)
  have hc : 0 ≤ decay N := by unfold decay; positivity
  rw [meanNorm,div_le_iff₀ hm]
  refine (sum_le_sum (fun s _ => packSparseBound hN s)).trans ?_
  rw [← mul_sum,sum_comm]
  have he := sum_le_sum (s := Icc 1 (Nat.sqrt N)) (fun b hb =>
    sumCol hN (mem_Icc.mp hb).1 (mem_Icc.mp hb).2)
  rw [← mul_sum] at he
  exact (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left (budgetSum hN) (by positivity)))
    (by positivity : (0:ℝ) ≤ 8*Nat.sqrt N)).trans_eq (by ring)
#print axioms meanOmission
end Rectangles.Analysis
