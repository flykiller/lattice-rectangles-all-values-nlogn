import FastPrepPlanGrid

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 195000
attribute [local irreducible] Level.prepare Level.slots Level.width Transfer.localSize Transfer.rep
  Direction.store Direction.table Level.index
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Charts
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' s' l' r' : α → ℕ}
variable {C' : α → ChartZ}
open Cells.Setup.Frame

variable {C : ChartZ} {D d l b : ℕ} {d' e' i' j' : α → ℕ}
open Transfer

def total (N : ℕ) :=
  indexTime N (Level.width N 4)+(indexTime N (Level.width N 3)+indexTime N (Level.width N 2)+1)+1

theorem writer (g : Cubes.Grid W) (r : Pages.Aux.Ready W) :
    Emits W (fun x ↦ Codec.indices.pack (Level.precompute (W.N x) (table (W.N x))))
      (fun x ↦ total (W.N x)) := by
  let d := fun k x ↦ Level.width (W.N x) k
  let data := fun i (j : α → ℕ) x ↦ Level.index (W.N x) (d i x) (j x) (table (W.N x))
  have a := single g r (Scale.width g.root 4) (Num.const 0)
  have b := single g r (Scale.width g.root 3) (Scale.width g.root 4)
  have c := single g r (Scale.width g.root 2) (Scale.width g.root 3)
  exact Emits.join (e := Codec.indexes) (a' := data 4 (fun _ ↦ 0)) a indexMeasured
    (Emits.join (e := Codec.indexes) (a' := data 3 (d 4)) b indexMeasured c)

theorem plans (g : Cubes.Grid W) (r : Pages.Aux.Ready W) (w p : Bool) :
    Emits W (fun x ↦ Codec.indices.pack (queryTree w p (W.N x)).plans)
      (fun x ↦ total (W.N x)) := by
  apply (writer g r).eq
  intro x
  simp only [queryTree,LeafPath.computedTree,Level.make,table]

theorem measured : Measured Codec.indices :=
  Measured.via (Measured.pair (Measured.pair indexMeasured Codec.indexes) Codec.indexes) _

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
