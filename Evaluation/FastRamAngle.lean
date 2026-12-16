import FastRamCounts
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


open Seeds (steps common)
def numerator (H c : ℕ) := common H * (c:ℤ)*2^steps H
def divisor (H n : ℕ) := 2^(2*(steps H+10))*n

theorem piNonnegative (H : ℕ) : 0 ≤ common H := by
  let k := steps H+10
  have hh := abs_le.mp (Seeds.piError k)
  have he : 16/(2:ℝ)^k ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact le_trans (by norm_num : (16:ℝ) ≤ 2^4)
      (pow_le_pow_right₀ (by norm_num) (by unfold k; omega))
  have hg : (0:ℝ) ≤ (Seeds.piNum k:ℝ)/2^(2*k) := by linarith [Real.pi_gt_three]
  rw [le_div_iff₀ (by positivity),zero_mul] at hg
  change 0 ≤ Seeds.piNum k
  exact_mod_cast hg

theorem angleBounds (H : ℕ) {c : ℕ} (hn : 0 < n) (hc : c ≤ 2*n)
    (hs : n ≤ 2^R) (hw : 4*steps H+40+R < w) :
    0 ≤ numerator H c ∧ numerator H c < (2:ℤ)^w ∧
    (numerator H c).toNat < 2*(divisor H n*2^(2*(steps H+10))) ∧
    divisor H n*2^(2*(steps H+10)) < 2^w := by
  have hp := piNonnegative H
  have hu : common H ≤ (2:ℤ)^(3*(steps H+10)+3) :=
    (le_abs_self _).trans (Seeds.piSize _)
  have hb : (c:ℤ) ≤ 2*(n:ℤ) := by exact_mod_cast hc
  have hx : numerator H c ≤ (divisor H n:ℤ)*2^(2*(steps H+10)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hu hb (by positivity)
      (by positivity)) (by positivity : 0 ≤ (2:ℤ)^steps H)) ?_
    unfold divisor
    push_cast
    rw [show (2:ℤ)^(3*(steps H+10)+3)*(2*n)*2^steps H =
      (2:ℤ)^(3*(steps H+10)+3+1+steps H)*n by rw [pow_add _ _ (steps H),pow_succ]; ring,
      mul_right_comm ((2:ℤ)^(2*(steps H+10))) (n:ℤ),← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) (by omega)) (by positivity)
  have hy : divisor H n*2^(2*(steps H+10)) < 2^w := by
    unfold divisor
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)) ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hz : 0 ≤ numerator H c := by unfold numerator; positivity
  have ht : numerator H c < (2:ℤ)^w := hx.trans_lt (by exact_mod_cast hy)
  have hq : (numerator H c).toNat ≤ divisor H n*2^(2*(steps H+10)) := by
    rw [← Int.ofNat_le,Int.toNat_of_nonneg hz,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat]
    exact hx
  have hpos : 0 < divisor H n*2^(2*(steps H+10)) := by unfold divisor; positivity
  exact ⟨hz,ht,by omega,hy⟩

