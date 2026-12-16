import FastPrepTallyPeaks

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

structure Data (W : World α) : Prop extends Cubes.Grid W where
  rows : Present W bundle
  tree : Present W marked

theorem Data.extend (h : Data W) (v : Extends U W q) : Data U :=
  ⟨h.toGrid.extend v,h.rows.extend v,h.tree.extend v⟩

theorem Data.rowCaps (h : Data W) :
    RowCaps (k := orders) (env W) id (fun x ↦ queryRows (W.N x)) := by
  have t := bundleRead h.rows
  exact ⟨⟨Node.vector t.factors.first,Node.vector t.factors.second⟩,
    ⟨number t.first.plain,number t.first.weighted⟩,
    ⟨number t.second.plain,number t.second.weighted⟩,number t.powers⟩

theorem Data.planCaps (h : Data W) (w p : Bool) :
    PlanCaps (env W) (fun x ↦ queryTree w p (W.N x)) := by
  have t := markedRead h.tree w p
  exact ⟨number t.chart,number t.box⟩

theorem Data.mass (h : Data W) (w : Bool) :
    Num (env W) (fun x ↦ sampleMass (W.N x) w) :=
  V.mass (u := fun x ↦ nodeSamples orders (W.N x) w) (Samples.values h.input w)

theorem Data.caps (h : Data W) (w p : Bool) : Caps W w p := by
  have g := Node.slowGrid (Scale.sizes h.input h.root (Num.const 0)).grid
  have d := h.mass w
  have t := (h.planCaps w p).endpoint g d orders Build.Q w
  refine ⟨?_,?_,?_⟩
  · simp only [turnBound]
    exact h.rowCaps.rotate g
  · simp only [regBoundAt]
    exact h.rowCaps.regular g d
  · simp only [fldBoundAt]
    exact t.add t

end Tallies
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
