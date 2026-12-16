import FastCookSafety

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
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Safe Line.ZTransform
namespace Phases

def seedData (p : Spec) := Codec.vec.via p.ratio
def precursors (p : Spec) := (seedData p).both (Arena.column p.states)
def table (p : Spec) := (precursors p).both (Arena.column p.output)

theorem linear : BSize.Linear digits :=
  (BSize.Linear.bit.mul 54).add (BSize.Linear.fixed 606)

namespace Small
variable {p : Spec} (h : Small p)
include h

theorem seedBound : Tapes.Bound (seedData p) := by
  apply Tapes.Bound.ofFamily (k:=2) FixedWidth.vec.measured (BSize.singleVec linear h.seed)
  intro N hn;change 2 ≤ _;omega

theorem stateSize (N : ℕ) (hn : 2^32 ≤ N) : (p.states N).size ≤ 9*N := by
  rw [Spec.statesSize]
  have := h.count N hn
  omega

theorem stateBound : Tapes.Bound (Arena.column p.states) := by
  refine Arena.columnBound (Exact.boundedColumn linear h.stateSize ?_) h.stateSize
  intro N hn i hi
  rw [Spec.statesSize] at hi
  rw [Spec.readState (Nat.le_of_lt_succ hi)]
  exact h.state N hn i (by omega)

theorem outputSize (N : ℕ) (hn : 2^32 ≤ N) : (p.output N).size ≤ 8*N :=
  (p.exportSize _).trans_le (h.count _ hn)

theorem outputBound : Tapes.Bound (Arena.column p.output) := by
  refine Arena.columnBound (Exact.boundedColumn linear h.outputSize ?_) h.outputSize
  intro N hn i hi
  rw [Spec.exportSize] at hi
  rw [Spec.readExport hi]
  exact shrinkWithin (h.state _ hn _ hi.le) (by positivity)

theorem bound : Tapes.Bound (table p) :=
  (h.seedBound.both h.stateBound).both h.outputBound

end Small
end Phases
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
