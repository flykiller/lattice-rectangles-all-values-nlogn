import FastPoleCenter
import FastCenterSeed
namespace Rectangles.Analysis.Digits.Fast.Center
open Line Line.Fixed Safe Far Line.ZTransform
open Series (Counted asC rawPhase factor)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
variable {N s b k d j m i : ℕ} {w p : Bool}

theorem gridUpper (N : ℕ) : Level.denominator N ≤ 2^(precision N+1) := by
  have hn : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_succ]
  omega

theorem sizeUpper (N : ℕ) : size N (Level.denominator N) ≤ 36*2^(2*precision N) := by
  have h := gridUpper N
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h) h).trans (le_of_eq ?_)
  rw [pow_succ,two_mul,pow_add]
  ring

theorem arcBound (N b : ℕ) :
    (setup N (Level.denominator N) b).2 ≤ 2*(b+4*precision N+34) := by
  let g := size N (Level.denominator N)
  have he : g ≤ 36*2^(2*precision N) := sizeUpper N
  have hp : 0 < 2^(2*precision N) := by positivity
  have ha : extra (g+g+1) ≤ 2*precision N+9 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    norm_num
    omega
  have hb : extra (g+1+1) ≤ 2*precision N+8 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    norm_num
    omega
  rw [setupEq]
  change 2*(piBits g b+6) ≤ _
  have hu : extra 2 ≤ 4 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by decide)
  have hv : extra (2+4+1) ≤ 5 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by decide)
  rw [piBits]
  omega

end Rectangles.Analysis.Digits.Fast.Center
