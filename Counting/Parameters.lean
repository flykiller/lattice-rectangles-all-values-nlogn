import Tail
import Certified

noncomputable section
namespace Rectangles.Analysis
open Real Filter
open Window

/-- Least power of two strictly greater than ceil(3N/2). -/
def grid (N : ℕ) := 2 ^ Nat.clog 2 ((3*N+1)/2+1)
def ratio (N : ℕ) : ℝ := N / (grid N : ℝ)
def spanP (N : ℕ) := max 82 (18 + 8*precision N/7)
def widthNum (N : ℕ) : ℕ :=
  min (16 * Nat.sqrt N) (if 32*spanP N ≤ Nat.sqrt N then 32*spanP N else 16*Nat.sqrt N)
def angle (N : ℕ) : ℝ := π * (widthNum N : ℝ) / (32 * Nat.sqrt N)

theorem gridBounds (N : ℕ) (hN : 2 ≤ N) :
    N < grid N ∧ grid N ≤ 4*N ∧ 3*N < 2*grid N := by
  let k := (3*N+1)/2 + 1
  have hk : 1 < k := by unfold k; omega
  have hl := Nat.le_pow_clog (by decide : 1 < 2) k
  have hu := Nat.pow_pred_clog_lt_self 2 hk
  have he := Nat.clog_pos (by decide : 1 < 2) (show 2 ≤ k by omega)
  have heq : 2 ^ Nat.clog 2 k = 2 ^ (Nat.clog 2 k).pred * 2 := by
    rw [← pow_succ]; exact congrArg (fun t : ℕ => 2^t) (Nat.succ_pred_eq_of_pos he).symm
  change N < 2^Nat.clog 2 k ∧ 2^Nat.clog 2 k ≤ 4*N ∧ 3*N < 2*(2^Nat.clog 2 k)
  have he' : k = (3*N+1)/2 + 1 := rfl
  omega

theorem ratioBounds (N : ℕ) (hN : 2 ≤ N) :
    0 ≤ ratio N ∧ ratio N ≤ 2/3 := by
  obtain ⟨hl,_,he⟩ := gridBounds N hN
  have h : 0 < (grid N : ℝ) := by exact_mod_cast (show 0 < grid N by omega)
  unfold ratio
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ h (by norm_num)]
  linarith [show (3:ℝ)*N < 2*grid N by exact_mod_cast he]

theorem precisionBound (N : ℕ) : N ≤ 2 ^ precision N :=
  (Nat.le_add_right N 2).trans (Nat.le_pow_clog (by decide : 1 < 2) (N+2))

private theorem dominates (p : ℕ) (hp : 256 ≤ p) :
    (400*p)^2 + 2 ≤ 2^p.pred := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have h : 2^p.succ.pred = 2^p.pred * 2 := by
      rw [← pow_succ,Nat.pred_succ]; exact congrArg (fun t : ℕ => 2^t) (Nat.succ_pred_eq_of_pos (by omega : 0 < p)).symm
    rw [h]
    nlinarith [Nat.mul_le_mul_right p hp]

theorem large (N : ℕ) (hN : 2^256 ≤ N) :
    256 ≤ precision N ∧ 400 * precision N ≤ Nat.sqrt N := by
  have h := precisionBound N
  have hp : 256 ≤ precision N := by
    by_contra! hsmall
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hsmall
    exact (not_lt_of_ge (hN.trans h)) this
  have hu : 2^(precision N).pred < N+2 :=
    Nat.pow_pred_clog_lt_self 2 (by omega)
  have hd := dominates _ hp
  rw [sq] at hd
  refine ⟨hp,?_⟩
  by_contra! hsmall
  rw [Nat.sqrt_lt] at hsmall
  omega

theorem spanAngle {N : ℕ} (h : 32*spanP N ≤ Nat.sqrt N) :
    0 < angle N ∧ angle N ≤ 1/10 ∧ 1/(Nat.sqrt N : ℝ) ≤ angle N/256 ∧
    π*spanP N = (Nat.sqrt N : ℝ)*angle N := by
  have hh : (82:ℝ) ≤ spanP N := by exact_mod_cast (show 82 ≤ spanP N by unfold spanP; omega)
  have hk : 32*(spanP N:ℝ) ≤ Nat.sqrt N := by exact_mod_cast h
  have hp : (0:ℝ) < Nat.sqrt N := by linarith
  have he : angle N = π*spanP N/Nat.sqrt N := by
    rw [angle,widthNum,ite_eq_left h,min_eq_right (by omega)]
    push_cast
    ring
  have hu := mul_le_mul_of_nonneg_right pi_lt_d4.le (Nat.cast_nonneg (α := ℝ) (spanP N))
  have hl := mul_le_mul_of_nonneg_right pi_gt_d4.le (Nat.cast_nonneg (α := ℝ) (spanP N))
  rw [he]
  refine ⟨div_pos (mul_pos pi_pos (by linarith)) hp,?_,?_,?_⟩
  · rw [div_le_iff₀ hp]; linarith
  · rw [div_le_div_iff₀ hp (by norm_num),div_mul_cancel₀ _ hp.ne']
    linarith
  · field_simp

theorem angularParams (N : ℕ) (hN : 2^256 ≤ N) :
    0 < angle N ∧ angle N ≤ 1/10 ∧ 1/(Nat.sqrt N : ℝ) ≤ angle N/256 ∧
    π*kappa (ratio N)*(precision N) ≤ (Nat.sqrt N : ℝ)*angle N := by
  obtain ⟨hl,hu⟩ := large N hN
  obtain ⟨ha,hb,hc,hd⟩ := spanAngle (N := N) (by unfold spanP; omega)
  refine ⟨ha,hb,hc,?_⟩
  rw [← hd,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  have hx : kappa (ratio N) ≤ 1 := by unfold kappa; linarith [(ratioBounds N (by omega)).2]
  exact (mul_le_of_le_one_left (by positivity) hx).trans (by exact_mod_cast
    (show precision N ≤ spanP N by unfold spanP; omega))

/-- Uniform in the coefficient index and in all arrays with the same growth constant. -/
theorem uniformAliasing (C : ℝ) (hc : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n ≤ N, ∀ a : ℕ → ℂ, growth C a →
      ‖leakage a (grid N) n (radius (grid N) (precision N))‖ < ε := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (budgetLimit C) ε hε)
  refine ⟨max 2 A,?_⟩
  intro N hN n hn a ha
  have h : 2 ≤ N := by omega
  obtain ⟨hl,hu,_⟩ := gridBounds N h
  have he := hA N (by omega)
  rw [Real.dist_eq,sub_zero] at he
  exact lt_of_le_of_lt (leakageBound hc ha h hn hl hu (precisionBound N))
    (lt_of_le_of_lt (le_abs_self _) he)

#print axioms angularParams
#print axioms uniformAliasing
end Rectangles.Analysis
