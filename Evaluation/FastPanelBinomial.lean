import DigitWindow

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

noncomputable section

/-- Coefficient of Z^j in (c + Z)^i. -/
def entry (i j : ℕ) (c : ℂ) : ℂ := (i.choose j : ℂ) * c^(i-j)

def evaluate (d : ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑ j ∈ range d, a j * z^j

def expand (i d : ℕ) (c z : ℂ) := evaluate d (fun j ↦ entry i j c) z

theorem entryZero (i : ℕ) (c : ℂ) : entry i 0 c = c^i := by simp [entry]

theorem next (i j : ℕ) (c : ℂ) :
    entry (i+1) (j+1) c = c*entry i (j+1) c + entry i j c := by
  by_cases h : j < i
  · have e : i+1-(j+1) = i-(j+1)+1 := by omega
    have e' : i-(j+1)+1 = i-j := by omega
    simp only [entry,Nat.choose_succ_succ,Nat.cast_add,e]
    rw [← e',pow_succ]
    ring
  · simp [entry,Nat.choose_succ_succ,Nat.choose_eq_zero_of_lt (by omega : i < j+1)]

theorem grow (i d : ℕ) (c z : ℂ) :
    expand (i+1) (d+1) c z = c * expand i (d+1) c z + z * expand i d c z := by
  unfold expand evaluate
  rw [sum_range_succ',sum_range_succ']
  have e (k : ℕ) : entry (i+1) (k+1) c * z^(k+1) =
      c * (entry i (k+1) c * z^(k+1)) + z * (entry i k c * z^k) := by
    rw [next,pow_succ z]
    ring
  simp only [e,entryZero,pow_zero,mul_one,sum_add_distrib,← Finset.mul_sum]
  rw [pow_succ]
  ring

theorem start (d : ℕ) (c z : ℂ) : expand 0 (d+1) c z = 1 := by
  simp [expand,evaluate,sum_range_succ',entry,Nat.choose_eq_zero_of_lt]

end

end Rectangles.Analysis.Digits.Fast.Panel
