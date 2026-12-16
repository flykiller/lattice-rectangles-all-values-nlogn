import FastPrepFullVerified

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k B C D K L R : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Service
open Line Line.Fixed RegularCount Tensor World World.Directory Setup Setup.SeriesWork
attribute [local irreducible] Directory.words Relocate.limit

def Adequate (K : ℕ) :=
  ∀ N, 2^32 ≤ N → Relocate.limit N ≤ K*N

theorem peak : ∃ K : ℕ, Adequate K := Relocate.footprint

theorem capacity (h : Adequate K) (hn : 2^32 ≤ N) : 20 ≤ K*N ∧ N ≤ K*N := by
  have t := (Full.low N).trans (h N hn)
  unfold divisionSpace at t
  omega

theorem exponent (ha : K+2 ≤ a) : K+precision N ≤ a*precision N := by
  have hp := precisionPos N
  apply le_trans _ (Nat.mul_le_mul_right _ ha)
  rw [Nat.add_mul]
  have := Nat.le_mul_of_pos_right K hp
  omega

theorem fits (ha : K+2 ≤ a) : K*N ≤ 2^(a*precision N) := by
  have t : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (exponent (N := N) ha))
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self.le) (by omega)

theorem gridRoom (ha : 2 ≤ a) : grid N ≤ 2^(a*precision N) := by
  apply RegularCount.gridFits
  have t := Nat.mul_le_mul_right (precision N) ha
  have := precisionPos N
  omega

theorem wordBudget : K*N+9 ≤ (K+9)*(N+1) := by
  rw [Nat.add_mul,Nat.mul_succ]
  omega

theorem bitBudget : (K*N+9)*(a*precision N) ≤ (K+9)*a*(N+1)*precision N := by
  rw [← Nat.mul_assoc,Nat.mul_right_comm (K+9)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ wordBudget)
end Cells.Service

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
