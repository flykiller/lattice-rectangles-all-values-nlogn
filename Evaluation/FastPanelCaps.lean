import FastPanelPlane
import FastScaleBound

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

theorem bitRoot (N : ℕ) : N.sqrt+1 ≤ 2^precision N := by
  have h : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
  have := Nat.sqrt_le_self N
  omega

theorem bitMagnitude (N d : ℕ) : magnitude N d ≤ 2^((d+1)*precision N) := by
  rw [Nat.mul_comm (d+1),pow_mul]
  exact Nat.pow_le_pow_left (bitRoot N) _

theorem bitCoeff (N d : ℕ) : N.sqrt * magnitude N d ≤ 2^((d+2)*precision N) := by
  rw [Nat.succ_mul (d+1),pow_add,mul_comm]
  exact Nat.mul_le_mul (bitMagnitude N d) ((Nat.le_succ _).trans (bitRoot N))

theorem bitWeights (N d B : ℕ) : weightBits N d B ≤ B + (d+2)*precision N + 12 := by
  have hr := RegularCount.extraBound ((Nat.le_succ _).trans (bitRoot N))
  have hs : magnitude N d + 1*1 + 1 ≤ 2^((d+1)*precision N+2) := by
    have := Nat.one_le_two_pow (n:=(d+1)*precision N)
    rw [pow_add]
    have := bitMagnitude N d
    omega
  have he : extra (1+1+1) = 4 := Nat.clog_pow 2 4 (by decide)
  unfold weightBits
  rw [he,Nat.succ_mul (d+1)]
  have := RegularCount.extraBound hs
  omega

theorem coeffBound (hn : 2 ≤ N) (hc : ‖c‖ ≤ 1) (b : Bool) (j : ℕ) :
    ‖coeff N b c j‖ ≤ (N.sqrt : ℝ) * magnitude N (j+1) := by
  have h := (sumGood hn (Nat.lt_succ_self j) b
    (a := (⟨1,fun k ↦ encode k c⟩ : Digits.Code))
    ⟨by simpa using hc,fun k ↦ encodeBound k c⟩ hc).bounded
  rw [heightBound,Nat.cast_mul] at h
  exact h

end Rectangles.Analysis.Digits.Fast.Panel
