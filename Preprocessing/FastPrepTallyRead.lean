import FastPrepTallyRows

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

theorem scaleRead (r : Present W rows) :
    Scales W.env (fun x ↦ (queryRows (W.N x)).kernel.weights) := by
  have g : Codec.rowTables.view W (fun x ↦ queryRows (W.N x)) := Packed.view r
  exact ⟨g.2.2.1,g.2.2.2⟩

theorem sizeRead (r : Present W rows) (s : Present W sizes) :
    RowCaps (k := orders) W.env id (fun x ↦ queryRows (W.N x)) := by
  unfold sizes at s
  obtain ⟨p,h⟩ := s.split
  have a (t b : Bool) : Num W.env (fun x ↦ rowCharge t b (queryRows (W.N x))) :=
    metricRead ((h.mode t).mode b)
  exact ⟨scaleRead r,⟨a false false,a false true⟩,⟨a true false,a true true⟩,metricRead p⟩

noncomputable def bundle := rows.both sizes

theorem bundleBound : Tapes.Bound bundle := rowBound.both sizeBound

theorem bundleMake (g : Cubes.Grid W) : Makes W bundle :=
  (rowMake g).join rowBound.measured (fun _ r ↦ sizeMake r)

theorem bundleRead (r : Present W bundle) :
    RowCaps (k := orders) W.env id (fun x ↦ queryRows (W.N x)) :=
  sizeRead r.split.1 r.split.2

end Tallies
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
