import FastWholeBranch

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

def Delivers (p : Plan) := ∀ N,
    ∃ (st : State (p.words N)) (j b : ℕ),
      Runs p.program (p.memory N) (init (p.words N) N) st j b ∧
      Rectangles.Paper.Exact N st ∧ j ≤ p.budget N ∧ b ≤ 6*p.words N*j

theorem execution : ∃ p : Plan, Delivers p := by
  obtain ⟨p⟩ := existsPlan
  exact ⟨p,p.halted⟩

end Unified
end Whole
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
