import FastWholeExecution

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

def peakWords := p.peak+10

theorem inputRoom (N : ℕ) : N ≤ p.memory N ∧ N < 2^p.words N ∧ p.memory N ≤ 2^p.words N := by
  have hn := p.room.input N
  refine ⟨?_,hn,?_⟩
  · rw [memory]
    split
    · exact Nat.le_succ _
    · have hh : divisionSpace N ≤ Reap.memory N := Arena.floor _ _
      unfold divisionSpace at hh
      omega
  · rw [memory]
    split
    · exact hn
    · next hl =>
      have hh := p.big.valid _ p.room.width N (le_of_not_gt hl)
      exact hh.2.2.1

theorem fits (N : ℕ) : Fits p.program N (p.words N) (p.memory N) :=
  Code.fits (p.inputRoom N).1 (p.inputRoom N).2.1 (p.inputRoom N).2.2 (p.room.whole N)

theorem space (N : ℕ) : p.memory N+9 ≤ p.peakWords*(N+1) := by
  rw [memory,peakWords,Nat.add_mul]
  split
  · omega
  · next hl =>
    exact (p.big.space N (le_of_not_gt hl)).trans (Nat.le_add_right _ _)

theorem checked (N : ℕ) :
    Fits p.program N (p.words N) (p.memory N) ∧ p.memory N+9 ≤ p.peakWords*(N+1) :=
  ⟨p.fits N,p.space N⟩

end Plan
end Unified
end Whole
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
