import AllWindows
import Poisson

/- The two means in Appendix B.2, with explicit constants for the actual
   radius in Safe.safePoint and every size at which the source switches to
   the large branch. The general identities in Poisson.lean are reused. -/
noncomputable section
namespace Rectangles.Analysis.Safe.KernelMeans
open Finset Real
variable {N b : ℕ}

theorem precisionLarge (hN : 2^32 ≤ N) : 32 ≤ precision N := by
  by_contra! h
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  have := precisionBound N
  omega

theorem smaller (N : ℕ) : boosted N ≤ rad N := by
  unfold boosted rad radius
  rw [Real.exp_le_exp]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [Real.pi_pos]

theorem spare (hN : 2^32 ≤ N) (hb : 0 < b) (hb' : b ≤ 2*N.sqrt) :
    (1 - boosted N ^ b)⁻¹ ≤ 5*N/((precision N : ℝ)*b) := by
  have hg := gridBounds N (by omega)
  have hh := sparseFrom (show 2^24 ≤ N by omega)
  unfold spanP at hh
  have ph := precisionLarge hN
  have hp : 0 < (precision N : ℝ) := by exact_mod_cast (show 0 < precision N by omega)
  have hg0 : 0 < (grid N : ℝ) := by exact_mod_cast (show 0 < grid N by omega)
  have hg1 : (grid N : ℝ) ≤ 4*N := by exact_mod_cast hg.2.1
  have hpb : (precision N : ℝ)*b ≤ N := by
    have h : precision N * b ≤ N.sqrt * N.sqrt := by
      have := Nat.mul_le_mul_left (precision N) hb'
      rw [← Nat.mul_assoc] at this
      exact this.trans (Nat.mul_le_mul_right _ (by omega))
    exact_mod_cast h.trans (Nat.sqrt_le N)
  let y := (b : ℝ) * (2 * π * (2 * precision N + 69) / (9 * grid N))
  have hy : 0 < y := by unfold y; positivity
  have hr : boosted N ^ b = exp (-y) := by
    rw [boosted,radius,← exp_nat_mul]
    unfold y
    push_cast
    congr 1
    ring
  rw [hr]
  refine (radialInv hy).trans ?_
  have hi : y⁻¹ ≤ 4*N/((precision N : ℝ)*b) := by
    rw [inv_le_iff_one_le_mul₀ hy]
    unfold y
    field_simp
    have he : 9*(precision N : ℝ) ≤ 2*π*(2*precision N+69) := by
      nlinarith only [pi_gt_d4, hp, mul_le_mul_of_nonneg_right pi_gt_d4.le hp.le]
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_left hg1 hp.le]
  have he := (le_div_iff₀ (by positivity : 0 < (precision N : ℝ)*b)).mpr
    (by simpa using hpb : (1:ℝ)*(precision N*b) ≤ N)
  rw [mul_div_assoc] at hi ⊢
  linarith

theorem logarithm (hN : 2^32 ≤ N) (hb : 0 < b) (hb' : b ≤ 2*N.sqrt) :
    1-3*log (1 - boosted N ^ b) ≤ 5*precision N := by
  have hg := gridBounds N (by omega)
  obtain ⟨hr,hu⟩ : 0 < boosted N ∧ boosted N < 1 := radiusUnit _ _ (by omega : 0 < grid N)
  have ht := sub_pos.mpr (pow_lt_one₀ hr.le hu hb.ne')
  have hp : (32 : ℝ) ≤ precision N := by exact_mod_cast precisionLarge hN
  have he : (1-boosted N^b)⁻¹ ≤ 5*(2:ℝ)^precision N := by
    refine (spare hN hb hb').trans ?_
    have h : 1 ≤ (precision N : ℝ)*b :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hb)
    exact (div_le_self (by positivity) h).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast precisionBound N) (by norm_num))
  have h := log_le_log (inv_pos.mpr ht) he
  rw [log_inv,log_mul (by norm_num) (by positivity),log_pow] at h
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num),
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) (precision N))]

theorem phase (N b s : ℕ) :
    1-safePoint N s^b = distPole (boosted N^b) ((root (grid N)^b)^s) := by
  rw [safePoint,mul_pow,← pow_mul,Nat.mul_comm s b,pow_mul,distPole,Complex.ofReal_pow]

theorem means (hN : 2^32 ≤ N) (hb : 0 < b) (hb' : b ≤ 2*N.sqrt) :
    (∑ s ∈ range (grid N), (‖1-safePoint N s^b‖)⁻¹) / (grid N : ℝ) ≤ 5*precision N ∧
    (∑ s ∈ range (grid N), (‖1-safePoint N s^b‖^2)⁻¹) / (grid N : ℝ) ≤
      15*N/((precision N : ℝ)*b) := by
  have hg := (gridBounds N (by omega)).1
  have hm : 0 < grid N := by omega
  have hmr : 0 < (grid N : ℝ) := by positivity
  obtain ⟨hw,hn,_,ht1,hl⟩ := rootCycle (by omega : 2 ≤ N) hb
  have hp : 0 < boosted N := (radiusUnit _ _ hm).1
  have htv : 0 ≤ boosted N ^ b := (pow_pos hp _).le
  have ht := pow_le_pow_left₀ hp.le (smaller N) b
  have hlt := ht.trans_lt ht1
  have hpow := (pow_le_pow_left₀ htv ht _).trans hl
  simp_rw [phase]
  constructor
  · rw [div_le_iff₀ hmr,mul_comm (5*_)]
    exact (linearMean hm hw hn htv hlt hpow).trans
      (mul_le_mul_of_nonneg_left (logarithm hN hb hb') hmr.le)
  · rw [div_le_iff₀ hmr,mul_comm (15*_/ _)]
    refine (squareMean hm hw hn htv hlt hpow).trans (mul_le_mul_of_nonneg_left ?_ hmr.le)
    exact (show 3/(1-boosted N^b) = 3*(1-boosted N^b)⁻¹ by ring).trans_le
      ((mul_le_mul_of_nonneg_left (spare hN hb hb') (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))

#print axioms means
open Lean in
run_cmd do
  for a in ← Lean.collectAxioms ``means do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo "Kernel means verified"
end Rectangles.Analysis.Safe.KernelMeans
end
