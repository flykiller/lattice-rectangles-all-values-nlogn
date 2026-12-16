import FastPrepAssemblySource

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

noncomputable def lower := Codec.modes (fun w ↦ Codec.modes (Lift.previous w))
noncomputable def prep := source.both lower

theorem lowerBound : Tapes.Bound lower :=
  Tapes.Bound.modes (fun w ↦ Tapes.Bound.modes (Lift.previousBound w))

theorem prepBound : Tapes.Bound prep := sourceBound.both lowerBound

theorem Context.lowerMake (h : Context W) : Makes W lower :=
  Makes.modes (fun w ↦ Tapes.Bound.modes (Lift.previousBound w))
    (fun w ↦ Makes.modes (Lift.previousBound w) (h.layers w).previousReady)

structure Prepared (W : World α) : Prop extends Context W where
  prior : Present W lower

theorem Prepared.extend (h : Prepared W) (v : Extends U W q) : Prepared U :=
  ⟨h.toContext.extend v,h.prior.extend v⟩

theorem Prepared.layerMake (h : Prepared W) (w p : Bool) : Makes W (Lift.result w p) :=
  (h.layers w).resultReady ((h.prior.mode w).mode p)

theorem prepRead (g : Cubes.Grid W) (hl : ∀ x, 2^32 ≤ W.N x) (t : Present W prep) :
    Prepared W :=
  ⟨context g hl t.split.1,t.split.2⟩

theorem prepMakeLarge (g : Cubes.Grid W) (hl : ∀ x, 2^32 ≤ W.N x) : Makes W prep := by
  apply (sourceMake g).join sourceBound.measured
  intro β U q v s
  exact (context (g.extend v) (fun y ↦ by rw [v.size]; exact hl _) s).lowerMake

theorem prepMake (g : Cubes.Grid W) : Makes W prep := by
  apply Makes.onLarge
  exact prepMakeLarge (g.extend (q := Subtype.val) ⟨fun _ ↦ rfl,fun x ↦ x⟩)
    (fun x ↦ x.property)

end Assembly
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
