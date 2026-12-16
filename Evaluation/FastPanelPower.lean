import FastPanelBank

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {B H : ℕ}

def scaledPoint (N H : ℕ) (T : Single.Bank) (s j : ℕ) :=
  takePoint N H T j (s*j)

def centerDigit (N H : ℕ) (T : Single.Bank) (i j : ℕ) :=
  takePoint N H T (i*pitch N (fine N)) (j*arcPitch N (fine N)+back N)

def displacement (N H : ℕ) (T : Single.Bank) (s j : ℕ) :=
  limit (Digits.sub (scaledPoint N H T s j)
    (centerDigit N H T (row N (fine N) j) (col N (fine N) s j))) 1

theorem atPower (hn : 2 ≤ N) (hj : j ≤ 2*N) (s : ℕ) (hb : B+6 ≤ H) :
    Tracked B (scaledPoint N H (makeBank N H) s j) (safePoint N s^j) := by
  rw [safePoint,mul_pow,← pow_mul]
  exact pointRead hn hj _ hb

theorem centerRead (hn : 2^32 ≤ N) (hi : i < side N (fine N)) (j : ℕ) (hb : B+6 ≤ H) :
    Tracked B (centerDigit N H (makeBank N H) i j) (target N i j) := by
  have he : i*pitch N (fine N) ≤ 2*N.sqrt :=
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hi)).trans (Nat.div_mul_le_self _ _)
  have hc := Nat.sqrt_le_self N
  rw [target,center,point,mul_assoc,← pow_add]
  exact pointRead (by omega) (by omega) _ hb

theorem activeIndex (hj : j ∈ indices N.sqrt) : j ≤ 2*N := by
  have := (mem_Ico.mp hj).2
  have := Nat.sqrt_le_self N
  omega

theorem changeRead (hn : 2^32 ≤ N) (hj : j ∈ indices N.sqrt) (ha : active N s j)
    (hb : B+9 ≤ H) :
    Tracked B (displacement N H (makeBank N H) s j)
      (safePoint N s^j - atIndex N s j (fine N)) := by
  obtain ⟨hl,_,_,_,hz⟩ := site hn hj ha (fine N)
  have hv : B+3+6 ≤ H := by omega
  have hc := centerRead hn hl (col N (fine N) s j) hv
  have hx := atPower (by omega : 2 ≤ N) (activeIndex hj) s hv
  exact (hx.minus hc).cap (by rw [Nat.cast_one]; exact smallGap (by omega : 0 < N) hz)

end Rectangles.Analysis.Digits.Fast.Panel
