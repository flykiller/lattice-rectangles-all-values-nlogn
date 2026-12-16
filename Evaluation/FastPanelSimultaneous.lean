import FastPanelAnswer

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def budgetFactor (g : ℕ) := extra (shorter g)+3*terms g+2+5+4*shorter g+9

theorem preloadBound (N g B : ℕ) :
    preload N g B ≤ B + budgetFactor g*precision N := by
  have he := extraBudget (rangeBit N g) (show 1 ≤ 2^0 by decide)
  have ht := Nat.le_mul_of_pos_right (extra (shorter g)+5+4*shorter g+9)
    (RegularCount.precisionPos N)
  unfold preload needed budgetFactor
  simp only [Nat.add_mul,Nat.mul_assoc] at he ht ⊢
  omega

def work (N g : ℕ) := g*precision N+2
def storedBits (N g : ℕ) := preload N g (work N g)

theorem storedWidth (N g : ℕ) : storedBits N g ≤ (g+2+budgetFactor g)*precision N := by
  apply (preloadBound N g (work N g)).trans
  unfold work
  rw [Nat.add_mul,Nat.add_mul]
  have := RegularCount.precisionPos N
  omega

theorem sourceWidth (N g : ℕ) :
    weightBits N (terms g) (coarseScale N g (storedBits N g)) ≤
      (g+2+budgetFactor g + originWidth g + terms g + 14)*precision N := by
  apply (allDigits N g _).trans
  have h := storedWidth N g
  simp only [Nat.add_mul] at h ⊢
  omega

def solve (N g s j : ℕ) :=
  calculate N g (work N g) (storedBits N g) (prepare N g (storedBits N g)) s j

theorem simultaneous (hn : 2^32 ≤ N) (hj : j ∈ indices N.sqrt) (ha : active N s j) (g : ℕ) :
    ‖unpack (work N g) (solve N g s j).1 -
      Window.W (slope N) (Analysis.order N) (safePoint N s^j)‖ ≤ stepSize (g*precision N) ∧
    ‖unpack (work N g) (solve N g s j).2 -
      Window.dotW (slope N) (Analysis.order N) (safePoint N s^j)‖ ≤ stepSize (g*precision N) := by
  rw [← undotted (by omega : 0 < N),← dotted (by omega : 0 < N)]
  exact ⟨queryError hn hj ha false le_rfl le_rfl,queryError hn hj ha true le_rfl le_rfl⟩

end Rectangles.Analysis.Digits.Fast.Panel
