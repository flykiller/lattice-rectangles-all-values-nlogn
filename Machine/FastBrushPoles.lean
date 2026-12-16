import FastBrushFinish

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
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Roll
open Chunk Canopy
open Line.ZTransform (load)
variable {b : ℕ} {ord : Bool} {I B J : α → ℕ}

def poles := (Arena.column (fun N ↦ Exact.pole N false)).both
  (Arena.column (fun N ↦ Exact.pole N true))
noncomputable def complete := solved.both poles

theorem measurePoles : Measured poles :=
  Measured.pair (Measured.via vectorMeasure _) _

theorem spacePoles : Tapes.LinearSpace poles := by
  refine ⟨51,fun N hn ↦ ?_⟩
  have he : (poles.pack N).length = 6*MainFFT.len N+3 := by
    change (pairCode.pack (Exact.pole N false,Exact.pole N true)).length = _
    simp only [pairCode,Codec.pairLength,Strand.vectorWords,poleSize]
    omega
  rw [he]
  have := Cook.Phases.mainSize _ hn
  omega

theorem output (h : Cook.Inputs W) (u : Tapes.Present W archive) : Issued.Total W poles := by
  refine Issued.total (Issued.pair vectorMeasure (write h u false) (write h u true)) 67 ?_
  intro x hn
  have := Cook.Phases.mainSize _ hn
  have := Nat.le_mul_of_pos_right (W.N x) (precisionPos (W.N x))
  unfold time
  omega

theorem assembled : Arena.Recipe complete :=
  Issued.chain recipe measurePoles spacePoles (fun h a ↦ output h a.split.2)

theorem present (u : Tapes.Present W complete) (ord : Bool) :
    Tapes.Present W (Arena.column (fun N ↦ Exact.pole N ord)) := by
  cases ord
  · exact u.split.2.split.1
  · exact u.split.2.split.2

theorem prior (h : Cook.Inputs W) (u : Tapes.Present W complete) : Canopy.Supplied W :=
  Canopy.unpack h u.split.1.split.1

end Roll
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
