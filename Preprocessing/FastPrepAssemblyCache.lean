import FastPrepTallySeeds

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

namespace Assembly
open Cells.Setup.Frame Tapes
open Nodal (orders)
attribute [local irreducible] LeafBank.material LeafBank.values Level.stage
variable {w' p' : Bool}

noncomputable def leaves (w : Bool) := Codec.cache.via (fun N ↦ LeafBank.material N w)
noncomputable def caches := Codec.modes leaves

theorem measureLeaf : Frame.Measured Codec.leaf := by
  have g : Frame.Measured Codec.vecList := Frame.Measured.array FixedWidth.vec.measured 0
  intro α W n x hs
  exact Frame.Measured.via (Frame.Measured.pair
    (Frame.Measured.plane (Frame.Measured.pair g Codec.vecList) (#[],#[]))
    (Codec.tips.array .empty)) (fun v : Leaf ↦ (v.tips,v.cells)) (a' := x) hs

theorem measureCache : Frame.Measured Codec.cache :=
  Frame.Measured.plane (Frame.Measured.array measureLeaf Codec.blank) #[]

theorem leavesBound (w : Bool) : Tapes.Bound (leaves w) :=
  ⟨measureCache.via _,BSize.cache w,
    LinearSpace.ofNext (k := (13+orders+orders*(11*orders)+6)*Leaves.budget)
      (fun _ hn ↦ Leaves.space hn w)⟩

theorem leavesMake (g : Cubes.Grid W) (w : Bool) : Makes W (leaves w) :=
  Makes.ofNext (Leaves.fullWriter g w).emit

theorem cacheBound : Tapes.Bound caches := Tapes.Bound.modes leavesBound

theorem cacheMake (g : Cubes.Grid W) : Makes W caches := Makes.modes leavesBound (leavesMake g)

def ordersTable := Pages.Aux.layout.via Pages.Aux.all
noncomputable def guides := Lift.cabinet.via Lift.guides

theorem ordersBound : Tapes.Bound ordersTable :=
  Tapes.Bound.ofFamily (k := Pages.Aux.bound) Pages.Aux.layoutSize Pages.Aux.family
    (fun _ hn ↦ Pages.Aux.space hn)

theorem guidesBound : Tapes.Bound guides :=
  Tapes.Bound.ofFamily (k := Lift.guideLimit) Lift.guideMeasure Lift.guideBound
    (fun _ hn ↦ Lift.guideSize hn)

theorem ordersMake (g : Cubes.Grid W) : Makes W ordersTable :=
  Makes.ofLinear (k := Pages.Aux.bound) (Pages.Aux.fullWriter g.input)

theorem guidesMake (g : Cubes.Grid W) (a : Present W ordersTable) : Makes W guides :=
  Lift.guideWriter g a

end Assembly
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
