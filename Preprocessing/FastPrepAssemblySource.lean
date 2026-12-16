import FastPrepAssemblyCache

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

noncomputable def inputs := Tallies.bundle.both (Tallies.marked.both caches)
noncomputable def source := ordersTable.both (guides.both inputs)

theorem inputsBound : Tapes.Bound inputs :=
  Tallies.bundleBound.both (Tallies.markedBound.both cacheBound)

theorem sourceBound : Tapes.Bound source :=
  ordersBound.both (guidesBound.both inputsBound)

theorem inputsMake (g : Cubes.Grid W) (s : Present W ordersTable) : Makes W inputs :=
  (Tallies.bundleMake g).both Tallies.bundleBound.measured
    ((Tallies.markedMake g s).both Tallies.markedBound.measured (cacheMake g))

theorem sourceMake (g : Cubes.Grid W) : Makes W source := by
  apply (ordersMake g).join ordersBound.measured
  intro β U q v s
  exact (guidesMake (g.extend v) s).both guidesBound.measured (inputsMake (g.extend v) s)

structure Context (W : World α) : Prop extends Tallies.Data W where
  cache : Present W caches
  plans : Present W guides
  large : ∀ x, 2^32 ≤ W.N x

theorem Context.extend (h : Context W) (v : Extends U W q) : Context U :=
  ⟨h.toData.extend v,h.cache.extend v,h.plans.extend v,
    fun y ↦ by rw [v.size]; exact h.large _⟩

theorem context (g : Cubes.Grid W) (hl : ∀ x, 2^32 ≤ W.N x) (s : Present W source) :
    Context W := by
  have t : Present W inputs := s.split.2.split.2
  exact ⟨⟨g,t.split.1,t.split.2.split.1⟩,t.split.2.split.2,s.split.2.split.1,hl⟩

theorem Context.inputsAt (h : Context W) (w : Bool) : Node.Inputs W w :=
  ⟨h.rows.split.1,(Present.mode h.cache w),h.tree.split.1.split.1⟩

theorem Context.layers (h : Context W) (w : Bool) : Lift.Input W w :=
  ⟨h.toGrid,h.inputsAt w,h.large,h.plans⟩

end Assembly
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
