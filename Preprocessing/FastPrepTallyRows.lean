import FastPrepTapeModes

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}

set_option maxHeartbeats 188000
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt

namespace Tallies
open Cells.Setup.Frame Frame.Buffer Tapes Nodal
variable {w' p' : Bool}

noncomputable def rows := Codec.rowTables.via queryRows

theorem measureRows : Frame.Measured Codec.rowTables :=
  Frame.Measured.via (Frame.Measured.pair
    (Frame.Measured.pair (Frame.Measured.via (Frame.Measured.pair
      FixedWidth.vec.measured Codec.vec) _) Codec.pillars)
    (Codec.series.pair Codec.series)) readTables

theorem rowBound : Tapes.Bound rows := by
  refine ⟨measureRows.via _,BSize.rows,?_⟩
  exact LinearSpace.ofNext (k := 4*Cubes.widthFactor+(6*(orders+1)+7)+4)
    (fun _ hn ↦ Cubes.rowSpace hn)

theorem rowMake (g : Cubes.Grid W) : Makes W rows :=
  Makes.ofNext (Cubes.fullWriter g).emit

noncomputable def powerSize := metric 4 (fun N ↦ Online.square id (queryRows N).powers)
noncomputable def seriesSize (t b : Bool) :=
  metric 8 (fun N ↦ rowCharge t b (queryRows N))

noncomputable def sizes := powerSize.both (Codec.modes (fun t ↦ Codec.modes (seriesSize t)))

theorem powerBound : Tapes.Bound powerSize :=
  metricBound (f' := queryRows) rowPowers BSize.rows

theorem seriesBound (t b : Bool) : Tapes.Bound (seriesSize t b) :=
  metricBound (f' := queryRows) (rowSeries t b) BSize.rows

theorem sizeBound : Tapes.Bound sizes :=
  powerBound.both (Tapes.Bound.modes (fun t ↦ Tapes.Bound.modes (seriesBound t)))

theorem sizeMake (r : Present W rows) : Makes W sizes := by
  have a : Makes W powerSize :=
    metricMake (f' := queryRows) rowPowers rowBound.memory r
  have b (x y : Bool) : Makes W (seriesSize x y) :=
    metricMake (f' := queryRows) (rowSeries x y) rowBound.memory r
  exact a.both powerBound.measured
    (Makes.modes (fun t ↦ Tapes.Bound.modes (seriesBound t))
      (fun t ↦ Makes.modes (seriesBound t) (b t)))

end Tallies
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
