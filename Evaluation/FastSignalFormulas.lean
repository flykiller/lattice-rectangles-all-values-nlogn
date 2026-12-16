import FastSignalStableProduct
import DigitPoint

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

theorem valFormula (hn : 0 < N) (s j : ℕ) :
    let X := safePoint N s ^ j
    dVal N (safePoint N s) j =
      X^N.sqrt * (Panel.value N false X * geom X) := by
  dsimp only [dVal,Window.D]
  rw [orderEq _ hn,Panel.undotted hn,mul_assoc]
  rfl

theorem unit (hn : 2 ≤ N) (s : ℕ) (hj : 0 < j) : ‖safePoint N s ^ j‖ < 1 := by
  rw [norm_pow]
  obtain ⟨he,hp⟩ := pointNorm hn s
  exact pow_lt_one₀ (norm_nonneg _) (he.trans_lt hp) hj.ne'

theorem dotFormula (hn : 2 ≤ N) (s : ℕ) (hj : 0 < j) :
    let X := safePoint N s ^ j
    dDot N (safePoint N s) j =
      X^N.sqrt * (Panel.value N false X * ((N.sqrt:ℂ)*geom X + moment X) +
        Panel.value N true X * geom X) := by
  dsimp only [dDot]
  rw [averageDot _ (by omega) (unit hn s hj)]
  simp only [Panel.value,Panel.avg,Panel.factor,ite_true,Bool.false_eq_true,ite_false,
    Nat.cast_one,mul_one,sum_mul,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [dotTail,pow_add,Nat.cast_add]
  ring

theorem largePrecision (hn : 2^32 ≤ N) : 33 ≤ precision N := by
  have h : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
  by_contra! h'
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : precision N ≤ 32)
  omega

theorem smallDivisor (hn : 2^32 ≤ N) {i : ℕ} (hi : 0 < i) (hu : i ≤ N.sqrt) :
    geomCap N i ≤ ((N/16 : ℕ):ℝ)/i := by
  have hN : 2 ≤ N := by omega
  have hg : 0 < (grid N:ℝ) := by exact_mod_cast (gridAll N).1
  have hc : (grid N:ℝ) ≤ 4*N := by exact_mod_cast (gridBounds N hN).2.1
  have hp : (33:ℝ) ≤ precision N := by exact_mod_cast largePrecision hn
  have hd : 20 ≤ Safe.depth N*N := by
    have hh : 720 ≤ 2*Real.pi*(2*((precision N:ℝ)+32)+5) := by
      linarith only [Real.pi_gt_d4,mul_le_mul_of_nonneg_left hp Real.pi_pos.le]
    rw [Safe.depth,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hc,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N)]
  have hs : 160*N.sqrt ≤ N :=
    (Nat.mul_le_mul_right _ (show 160 ≤ N.sqrt from Nat.le_sqrt.mpr (by omega))).trans (Nat.sqrt_le _)
  have he : 20*(i:ℝ)+N ≤ 20*((N/16:ℕ):ℝ) := by
    exact_mod_cast (show 20*i+N ≤ 20*(N/16) by omega)
  have hr : boosted N = Real.exp (-Safe.depth N) := by
    unfold boosted radius Safe.depth
    push_cast
    congr 1
    ring
  have hy : 0 < (i:ℝ)*Safe.depth N := by unfold Safe.depth; positivity
  rw [geomCap,hr,← Real.exp_nat_mul,mul_neg]
  refine (Rectangles.Analysis.radialInv hy).trans ?_
  have hi' : ((i:ℝ)*Safe.depth N)⁻¹ ≤ (N:ℝ)/20/i := by
    rw [inv_le_iff_one_le_mul₀ hy]
    field_simp
    linarith only [hd]
  apply (add_le_add (le_refl 1) hi').trans
  field_simp
  linarith

theorem pointInv (hn : 2^32 ≤ N) (s : ℕ) (hj : 0 < j) :
    let X := safePoint N s ^ j
    1-X ≠ 0 ∧ ‖(1-X)⁻¹‖ ≤ ((N/16 : ℕ):ℝ) := by
  have hN : 2 ≤ N := by omega
  have ht := unit hN s hj
  have h0 : 1 - safePoint N s ^ j ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h,norm_one] at ht
    exact ht.false
  have he := (pointNorm hN s).1
  have hr : 1-boosted N^j ≤ ‖1-safePoint N s^j‖ := by
    simpa only [norm_one,norm_pow,he] using norm_sub_norm_le (1:ℂ) (safePoint N s^j)
  have hz : 0 < boosted N ∧ boosted N < 1 := radiusUnit _ _ (gridAll N).1
  have hb : boosted N^j ≤ boosted N := pow_le_of_le_one hz.1.le hz.2.le hj.ne'
  refine ⟨h0,?_⟩
  rw [norm_inv]
  refine (inv_anti₀ (sub_pos.mpr hz.2) ((sub_le_sub_left hb 1).trans hr)).trans ?_
  simpa only [geomCap,pow_one,Nat.cast_one,div_one] using
    smallDivisor hn (show 0 < 1 by decide) (Nat.sqrt_pos.mpr (by omega))

end Rectangles.Analysis.Digits.Fast.Signal
