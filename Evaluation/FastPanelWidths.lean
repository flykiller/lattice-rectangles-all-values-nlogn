import FastPanelLayer

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open RegularCount (extraBound precisionPos)

theorem massBit (N g : ℕ) : mass N g ≤ 2^((terms g+2)*precision N) := bitCoeff _ _

theorem rangeBit (N g : ℕ) : rangeBound N g ≤ 2^((3*terms g+2)*precision N) := by
  have ht := Nat.le_mul_of_pos_right (terms g) (precisionPos N)
  refine (Nat.mul_le_mul Nat.lt_two_pow_self.le
    (Nat.mul_le_mul_left _ (massBit N g))).trans ?_
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
  omega

theorem extraBudget {x y u v : ℕ} (a : x ≤ 2^u) (b : y ≤ 2^v) :
    extra (x+y+1) ≤ u+v+5 := by
  have hu : x ≤ 2^(u+v) := a.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hv : y ≤ 2^(u+v) := b.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h : x+y+1 ≤ 2^(u+v+2) := by
    have := Nat.one_le_two_pow (n:=u+v)
    rw [pow_add]
    omega
  exact extraBound h

theorem scaleBound (N g B : ℕ) :
    coarseScale N g B ≤ B + (2*terms g+4)*precision N + extra (terms g)+terms g+12 := by
  have h := extraBudget (le_rfl : 2^terms g ≤ 2^terms g) (massBit N g)
  have f := extraBudget (massBit N g) (show 1 ≤ 2^0 by decide)
  unfold coarseScale shiftScale
  rw [show 2*terms g+4 = 2*(terms g+2) by omega,Nat.mul_assoc 2]
  omega

def originWidth (g : ℕ) := 2*terms g+4+extra (terms g)+terms g+12

theorem scaleLinear (N g B : ℕ) : coarseScale N g B ≤ B + originWidth g*precision N := by
  apply (scaleBound N g B).trans
  have h := Nat.le_mul_of_pos_right (extra (terms g)+terms g+12) (precisionPos N)
  unfold originWidth
  simp only [Nat.add_mul] at h ⊢
  omega

theorem allDigits (N g B : ℕ) : weightBits N (terms g) (coarseScale N g B) ≤
    B + (originWidth g + terms g + 14)*precision N := by
  apply (bitWeights _ _ _).trans
  have := scaleLinear N g B
  have hp := precisionPos N
  simp only [Nat.add_mul]
  omega

end Rectangles.Analysis.Digits.Fast.Panel
