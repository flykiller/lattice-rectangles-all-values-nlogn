import FastPrepTallyAtlas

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

noncomputable def pageSize := metric 25 (fun N ↦ Online.boxCap (Charts.table N))
noncomputable def chartSize := metric 14 (fun N ↦ Online.maxChart (computed N))
noncomputable def peaks := pageSize.both chartSize
noncomputable def marked := atlas.both peaks

theorem pageSizeBound : Tapes.Bound pageSize :=
  metricBound (f' := Charts.table) Buffer.boxes pageBound.digits

theorem chartSizeBound : Tapes.Bound chartSize :=
  metricBound (f' := computed) Buffer.plans chartBound.digits

theorem peakBound : Tapes.Bound peaks := pageSizeBound.both chartSizeBound

theorem peakMake (s : Present W atlas) : Makes W peaks := by
  have a : Makes W pageSize :=
    metricMake (f' := Charts.table) Buffer.boxes pageBound.memory s.split.1
  have b : Makes W chartSize :=
    metricMake (f' := computed) Buffer.plans chartBound.memory s.split.2
  exact a.both pageSizeBound.measured b

theorem markedBound : Tapes.Bound marked := atlasBound.both peakBound

theorem markedMake (g : Cubes.Grid W) (r : Pages.Aux.Ready W) : Makes W marked :=
  (atlasMake g r).join atlasBound.measured (fun _ s ↦ peakMake s)

theorem markedRead (s : Present W marked) (w p : Bool) :
    PlanCaps W.env (fun x ↦ queryTree w p (W.N x)) := by
  have h : Present W peaks := s.split.2
  constructor
  · simp only [chartEq]
    exact metricRead h.split.2
  · simp only [Node.boxesEq]
    exact metricRead h.split.1

end Tallies
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
