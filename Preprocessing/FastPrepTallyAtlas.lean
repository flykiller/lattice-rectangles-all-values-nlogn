import FastPrepBufferBoxes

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

noncomputable def computed (N : ℕ) := Level.precompute N (Charts.table N)
noncomputable def pages := Codec.boxes.via Charts.table
noncomputable def charts := Codec.indices.via computed
noncomputable def atlas := pages.both charts

theorem chartEq (w p : Bool) (N : ℕ) : (queryTree w p N).plans = computed N := by
  simp only [queryTree,LeafPath.computedTree,Level.make,computed,Charts.table]

theorem pageBound : Tapes.Bound pages := by
  refine ⟨Frame.Measured.boxes.via _,?_,Pages.Atlas.scale,?_⟩
  · have g := BSize.boxes false false
    simp only [Node.boxesEq] at g
    exact g
  · intro N hn
    have a := Pages.Atlas.space false false hn
    rw [Pages.Atlas.words,Node.boxesEq] at a
    exact a

theorem chartBound : Tapes.Bound charts := by
  refine ⟨Charts.measured.via _,?_,51*393216+11,?_⟩
  · have g := BSize.indices false false
    simp only [chartEq] at g
    exact g
  · intro N hn
    change (Codec.indices.pack (computed N)).length ≤ _
    rw [← chartEq false false,Charts.sameLength]
    exact Charts.space hn

theorem atlasBound : Tapes.Bound atlas := pageBound.both chartBound

theorem pageMake (h : Num W.env W.N) (r : Pages.Aux.Ready W) : Makes W pages := by
  have a := Pages.Atlas.fullWriter false false r h
  simp only [Pages.Atlas.words,Node.boxesEq] at a
  exact Makes.ofLinear (k := Pages.Atlas.scale) a

theorem chartMake (g : Cubes.Grid W) (r : Pages.Aux.Ready W) : Makes W charts := by
  have a := Charts.fullWriter g r false false
  simp only [chartEq] at a
  exact a

theorem atlasMake (g : Cubes.Grid W) (r : Pages.Aux.Ready W) : Makes W atlas :=
  (pageMake g.input r).both pageBound.measured (chartMake g r)

end Tallies
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
