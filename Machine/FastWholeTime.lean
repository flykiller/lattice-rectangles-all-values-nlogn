import FastWholeMemory

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Whole
open Service.Choose
variable {r t : Bank w} {b D E : ℕ} {u : Fragment} {v : Code}
namespace Unified
namespace Plan
variable (p : Plan)

def overhead := p.cutoff+8+(Short.code p.cutoff).len+1
def ticks := p.overhead + Reap.time p.core p.scale p.div
def factor := max p.ticks p.peakWords
def total := 6*p.scale*p.factor

theorem time (N : ℕ) : p.budget N ≤ p.ticks*(N+1)*precision N := by
  have hh : p.overhead ≤ p.overhead*((N+1)*precision N) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos N) (precisionPos N))
  rw [ticks,Nat.add_mul p.overhead,Nat.add_mul (p.overhead*(N+1)),budget]
  rw [← Nat.mul_assoc] at hh
  unfold overhead at *
  split <;> omega

theorem commands (N : ℕ) : p.budget N ≤ p.factor*(N+1)*precision N :=
  (p.time N).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left ..)))

theorem wordsBound (N : ℕ) : p.memory N+9 ≤ p.factor*(N+1) :=
  (p.space N).trans (Nat.mul_le_mul_right _ (le_max_right ..))

theorem common : p.factor ≤ p.total :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p.room.positive)

theorem timeBits {j b : ℕ} (hj : j ≤ p.budget N) (hb : b ≤ 6*p.words N*j) :
    b ≤ p.total*(N+1)*precision N^2 := by
  refine (hb.trans (Nat.mul_le_mul_left _ (hj.trans (p.commands N)))).trans_eq ?_
  unfold words total
  ring

theorem memoryBits (N : ℕ) :
    (p.memory N+9)*p.words N ≤ p.total*(N+1)*precision N := by
  refine (Nat.mul_le_mul_right _ (p.wordsBound N)).trans ?_
  have hh : p.scale*p.factor ≤ p.total := by
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 6))
  rw [show p.factor*(N+1)*p.words N = p.scale*p.factor*(N+1)*precision N by unfold words;ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)

end Plan
end Unified
end Whole
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
