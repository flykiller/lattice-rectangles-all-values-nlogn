import FastWholeCharges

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

theorem wordGoal : Rectangles.Paper.WordGoal := by
  obtain ⟨p,h⟩ := execution
  refine ⟨p.program,p.scale,p.factor,p.room.positive,fun N ↦ ?_⟩
  obtain ⟨st,j,b,hr,he,hj,_⟩ := h N
  exact ⟨p.memory N,j,b,st,p.fits N,hr,he,hj.trans (p.commands N),p.wordsBound N⟩

/-- A direct verification of all four inequalities using the same trace. -/
theorem fourBounds : Rectangles.Paper.Main := by
  obtain ⟨p⟩ := existsPlan
  refine ⟨p.program,p.scale,p.total,p.room.positive,fun N ↦ ?_⟩
  obtain ⟨hf,st,j,b,hr,he,hj,hm,hb,hs⟩ := p.charged N
  exact ⟨p.memory N,j,b,st,hf,hr,he,hj,hm,hb,hs⟩

end Unified
end Whole
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
