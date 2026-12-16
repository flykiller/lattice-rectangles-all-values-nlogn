import FastPanelDigits

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {a : Digits.Code} {b : Bool}

def magnitude (N d : ℕ) := (N.sqrt+1)^(d+1)
def multiplier (b : Bool) (i j : ℕ) := factor b i * i.choose j

def term (N d : ℕ) (b : Bool) (j : ℕ) (a : Digits.Code)
    (w : ℕ → Digits.Code) (i : ℕ) : Digits.Code :=
  Digits.mul (limit (num (multiplier b i j)) (magnitude N d))
    (Digits.mul (w i) (Ladder.raise a (i-j)))

theorem magnitudeBound (hi : i < N.sqrt) (hj : j < d) (b : Bool) :
    multiplier b i j ≤ magnitude N d := by
  have hf : factor b i ≤ N.sqrt+1 := by unfold factor; split <;> omega
  rw [magnitude,pow_succ',multiplier]
  exact Nat.mul_le_mul hf ((Nat.choose_le_pow i j).trans
    ((Nat.pow_le_pow_left (by omega : i ≤ N.sqrt+1) j).trans
      (Nat.pow_le_pow_right (by omega) hj.le)))

theorem termGood (hn : 2 ≤ N) (hi : i < N.sqrt) (hj : j < d) (b : Bool)
    (ha : Good a c) (hc : ‖c‖ ≤ 1) :
    Good (term N d b j a (win N) i)
      ((weights N i : ℂ) * (factor b i : ℂ) * entry i j c) := by
  have hu : Good (limit (num (multiplier b i j)) (magnitude N d))
      (multiplier b i j : ℂ) := by
    refine ⟨?_,(goodNum _).accurate⟩
    rw [Complex.norm_natCast]
    exact Nat.cast_le.mpr (magnitudeBound hi hj b)
  have he := hu.product ((goodWin hn hi).product (Ladder.correct ha hc (i-j)))
  unfold term
  convert he using 1
  simp only [entry,multiplier,Nat.cast_mul]
  ring

def sumCode (N d : ℕ) (b : Bool) (j : ℕ) (a : Digits.Code) (w : ℕ → Digits.Code) :=
  Digits.combine (List.range N.sqrt) (term N d b j a w)

theorem sumGood (hn : 2 ≤ N) (hj : j < d) (b : Bool)
    (ha : Good a c) (hc : ‖c‖ ≤ 1) :
    Good (sumCode N d b j a (win N)) (coeff N b c j) := by
  unfold sumCode coeff avg
  apply summed List.nodup_range (by ext; simp)
  intro i hi
  exact termGood hn (mem_range.mp hi) hj b ha hc

end Rectangles.Analysis.Digits.Fast.Panel
