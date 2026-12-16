import FastPanelSite
import CachedCode

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

namespace Ladder
variable {a : Digits.Code} {n : ℕ}

def mulUnit (a b : Digits.Code) := limit (Digits.mul a b) 1
def choose (a : Digits.Code) (n : ℕ) := if n%2 = 0 then num 1 else limit a 1

/-- Two products per bit. A zero bit gives the identity for the second one. -/
def chain (a : Digits.Code) (n : ℕ) : ℕ → Digits.Code
  | 0 => num 1
  | k+1 =>
    let v := chain a (n/2) k
    mulUnit (mulUnit v v) (choose a n)

def bits (n : ℕ) := Nat.clog 2 (n+1)
def raise (a : Digits.Code) (n : ℕ) : Digits.Code :=
  ⟨1,fun B ↦ (chain (Cached.save (B+8*bits n+2) a) n (bits n)).eval B⟩

theorem unitMul {b : Digits.Code} (ha : Good a x) (hb : Good b y)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    Good (mulUnit a b) (x*y) := by
  refine ⟨?_,(ha.product hb).accurate⟩
  rw [norm_mul]
  simpa only [mulUnit,limit,Nat.cast_one,one_mul] using
    mul_le_mul hx hy (norm_nonneg _) zero_le_one

theorem chooseGood (ha : Good a x) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    Good (choose a n) (x^(n%2)) := by
  unfold choose
  split
  · next h => simpa [h] using goodNum 1
  · rw [show n%2 = 1 by omega,pow_one]
    exact ⟨by simpa only [limit,Nat.cast_one] using hx,ha.accurate⟩

theorem chainGood (ha : Good a x) (hx : ‖x‖ ≤ 1) (hn : n < 2^k) :
    Good (chain a n k) (x^n) := by
  have hp (i : ℕ) : ‖x^i‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    simpa [chain,show n = 0 by omega] using goodNum 1
  | succ k ih =>
    rw [pow_succ] at hn
    have h := ih (n := n/2) (by omega)
    have h' := unitMul h h (hp _) (hp _)
    rw [← pow_add] at h'
    have g := unitMul h' (chooseGood ha hx n) (hp _) (hp _)
    rw [← pow_add,show n/2+n/2+n%2 = n by omega] at g
    exact g

theorem enough (n : ℕ) : n < 2^bits n := Nat.le_pow_clog (by decide : 1 < 2) (n+1)

theorem correct (ha : Good a x) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    Good (raise a n) (x^n) := by
  refine ⟨?_,fun B ↦ (chainGood (Cached.saveGood ha (B+8*bits n+2)) hx (enough n)).accurate B⟩
  simpa only [raise,norm_pow,Nat.cast_one] using pow_le_one₀ (norm_nonneg x) hx (n:=n)

end Ladder

end Rectangles.Analysis.Digits.Fast.Panel
