import FastPanelSimultaneous

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

/-- The tolerances of the paper are separate from the two implementation meshes. -/
def targetBits (N : ℕ) := max 1 (31*precision N/64-8)

theorem goals (hn : 2^32 ≤ N) (hg : 5 ≤ k) :
    stepSize (k*precision N) ≤ stepSize (targetBits N)^9 ∧
    stepSize (k*precision N) ≤ N.sqrt * stepSize (targetBits N)^8 := by
  have hp : 2 ≤ precision N := by
    have h : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : precision N ≤ 1)
    omega
  have hk : (1:ℝ) ≤ N.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
  have ht := Nat.mul_le_mul_right (precision N) hg
  rw [powerStep,powerStep]
  constructor
  · exact finer (by unfold targetBits; omega)
  · exact (finer (by unfold targetBits; omega : targetBits N*8 ≤ k*precision N)).trans
      (le_mul_of_one_le_left (small _) hk)

theorem precisionGoal (hn : 2^32 ≤ N) (hj : j ∈ indices N.sqrt) (ha : active N s j)
    (hg : 5 ≤ k) :
    let b := stepSize (targetBits N)
    ‖unpack (work N k) (solve N k s j).1 -
      Window.W (slope N) (Analysis.order N) (safePoint N s^j)‖ ≤ b^9 ∧
    ‖unpack (work N k) (solve N k s j).2 -
      Window.dotW (slope N) (Analysis.order N) (safePoint N s^j)‖ ≤ N.sqrt * b^8 := by
  obtain ⟨hw,hd⟩ := simultaneous hn hj ha k
  exact ⟨hw.trans (goals hn hg).1,hd.trans (goals hn hg).2⟩

end Rectangles.Analysis.Digits.Fast.Panel
