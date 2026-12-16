import FastBrushArray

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
namespace Third
open Line.ZTransform (load)
variable {I J R : α → ℕ}

attribute [local irreducible] Exact.input Signal.tables

def groups (N : ℕ) := (Exact.columns N).poles.groups
def tape := Arena.column groups
noncomputable def previous := Roll.complete.both ((tail.both gcdTape).both grouped)
noncomputable def complete := previous.both tape

theorem same (N : ℕ) : groups N = (makeGroups N (weightData N)).data :=
  (fastSpec N (weightData N)).1

theorem length (N : ℕ) : (groups N).size = side N := by
  rw [same,makeGroups]
  exact Array.size_ofFn

theorem value (hj : j < side N) : load (groups N) j =
    Line.ZTransform.shrink (2^groupGuard N) (load (groupScan N.sqrt (weightData N)).data j) := by
  unfold side at hj
  rw [same,makeGroups]
  simp only [load,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hj,
    Option.getD_some]

theorem guardUnit (h : Cook.Inputs W) : UnitAt W (fun x ↦ groupGuard (W.N x)) := by
  have hh := (Num.const 2).mul h.digits
  have hd : UnitAt W (fun x ↦ 2*precision (W.N x)) :=
    ⟨hh,Scale.unitOfLinear hh (BSize.Linear.bit.mul 2)⟩
  exact hd.add (UnitAt.fixed 6)

theorem write (h : Cook.Inputs W) (u : Tapes.Present W grouped) :
    Issued.Total W tape := by
  refine Route.issue (C:=2) (sizeNum h) length (fun N _ ↦ sideBound N) ?_
  intro β U q i v hi hl
  have hv := loadBins (h.extend v) (u.extend v) hi hl
  exact (hv.shrink (guardUnit (h.extend v)).unit.val).eq (fun y ↦ (value (hl y)).symm)

theorem previousSpace : Tapes.LinearSpace ((tail.both gcdTape).both grouped) :=
  (space.both spaceGcd).both spaceBins

theorem prepare (h : Cook.Inputs W) (u : Tapes.Present W Roll.complete) :
    Issued.Total W ((tail.both gcdTape).both grouped) := by
  have t := total h (Cook.loaded (Roll.prior h u).prior).2.2.1
  refine Issued.Total.next (Issued.Total.both t measure (totalGcd h))
    (Measured.pair measureGcd _) ?_
  intro β U q v z
  exact totalBins (h.extend v) z.split.1 z.split.2

theorem assembled : Arena.Recipe complete := by
  have hp : Arena.Recipe previous :=
    Issued.chain Roll.assembled (Measured.pair measureBins _)
      previousSpace (fun h a ↦ prepare h a)
  exact Issued.chain hp Route.measureColumn (Route.spaceColumn (C:=2) length
    (fun N _ ↦ sideBound N)) (fun h a ↦ write h a.split.2.split.2)

theorem present (u : Tapes.Present W complete) : Tapes.Present W tape := u.split.2

theorem prior (u : Tapes.Present W complete) : Tapes.Present W Roll.complete :=
  u.split.1.split.1

end Third
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
