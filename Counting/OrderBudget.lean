import FastRecovery

namespace Rectangles.Analysis.Line.Nodal

/-- Number of circular interpolation points minus one. -/
def stepsFor (m : ℕ) := max 108 ((m + 519) / 5)

theorem minOrders (m : ℕ) : 109 ≤ stepsFor m + 1 := by
  unfold stepsFor
  omega

theorem ordersUpper (m : ℕ) : stepsFor m + 1 ≤ m + 109 := by
  unfold stepsFor
  omega

/-- On the large branch the first block ends at P = 40. The next
ten bits add at most 109 to the required exponent. -/
theorem orderBudget (P B m : ℕ) (hp : 33 ≤ P) (hb : 500*B ≤ 2197*P+30180) :
    6*P + (P+1)/2 + 24 + B + m ≤ ((P+9)/10+1)*(stepsFor m+1) := by
  let r := (P+9)/10
  have hr : 4 ≤ r := by unfold r; omega
  have hs : P ≤ 10*r := by unfold r; omega
  have hn := Nat.mul_le_mul_left (r-4) (minOrders m)
  have hc : 520+m ≤ 5*(stepsFor m+1) := by unfold stepsFor; omega
  change _ ≤ (r+1)*_
  rw [show r+1 = r-4+5 by omega,Nat.add_mul]
  omega

/-- Minimal under this linear bound, including the first admissible block. -/
theorem leastOrders (m n : ℕ)
    (h : ∀ P B : ℕ, 33 ≤ P → 500*B ≤ 2197*P+30180 →
      6*P + (P+1)/2 + 24 + B + m ≤ ((P+9)/10+1)*n) :
    stepsFor m+1 ≤ n := by
  have ha := h 40 236 (by decide) (by decide)
  have hb := h 10000 43940 (by decide) (by decide)
  unfold stepsFor
  omega

theorem sizeAt119 : stepsFor 119 + 1 = 128 ∧ 6 * (stepsFor 119 + 1) = 768 := by decide

end Rectangles.Analysis.Line.Nodal
