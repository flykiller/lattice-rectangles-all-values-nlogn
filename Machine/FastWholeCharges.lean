import FastWholeTime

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

theorem charged (N : ℕ) :
    Fits p.program N (p.words N) (p.memory N) ∧
    ∃ (st : State (p.words N)) (j b : ℕ), Runs p.program (p.memory N) (init (p.words N) N) st j b ∧
      Rectangles.Paper.Exact N st ∧ j ≤ p.total*(N+1)*precision N ∧
      p.memory N+9 ≤ p.total*(N+1) ∧ b ≤ p.total*(N+1)*precision N^2 ∧
      (p.memory N+9)*p.words N ≤ p.total*(N+1)*precision N := by
  obtain ⟨st,j,b,hr,he,hj,hb⟩ := p.halted N
  have ht := Nat.mul_le_mul_right (N+1) p.common
  exact ⟨p.fits _,st,j,b,hr,he,(hj.trans (p.commands N)).trans (Nat.mul_le_mul_right _ ht),
    (p.wordsBound _).trans ht,p.timeBits hj hb,p.memoryBits N⟩

end Plan
end Unified
end Whole
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
