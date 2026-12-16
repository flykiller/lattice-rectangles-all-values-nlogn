import FastPrepCubeTotals

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 128000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Cubes
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {w' : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  Words.rowSigned

open Cells.Setup.Frame (arrLen arrTime)
noncomputable section

attribute [local irreducible] CyclicRow.build queryRows CyclicRow.touches
variable {b d f K : ℕ}

attribute [local irreducible] totalTime CenterValues.lowerTime
  totalLen CenterValues.lower Codec.stack Codec.series Codec.scalars Codec.pillars

theorem writer (g : Grid W) :
    Frame.Writer W (fun x ↦ Codec.rowTables.pack (queryRows (W.N x)))
      (fun x ↦ rowCost (W.N x)) := by
  have ha := writeSeries g (l := 1) (Or.inl rfl)
  have hb := writeSeries g (l := 2) (Or.inr rfl)
  have hc := CenterValues.writer g.input g.root
  refine (((ha.join hb).join hc).eq ?_).bound ?_
  · intro x
    simp only [CenterValues.lower,queryRows,InterpWidth.tables]
    rfl
  · intro x _
    rw [rowCost]
    omega

theorem fullWriter (g : Grid W) :
    Frame.Writer W (fun x ↦ Codec.rowTables.pack (queryRows (W.N x)))
      (fun x ↦ (4*(18*budget)+(14*(orders+1)+3)+4)*(W.N x+1)*precision (W.N x)) :=
  (writer g).bound (fun _ hx ↦ rowTime hx)

end
end Cubes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
