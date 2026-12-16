import FastPrepCubeWriter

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

attribute [local irreducible] rowCost rowLen

theorem program (h : X.HasRoot) (hp : ∀ x, X.Sound x → divisionSpace (X.N x) ≤ n x)
    (l : X.Located n (fun x ↦ rowLen (X.N x))) :
    X.Supplies n Codec.rowTables (fun x ↦ queryRows (X.N x))
      (fun x ↦ (4*(18*budget)+(14*(orders+1)+3)+4)*(X.N x+1)*precision (X.N x)) ∧
    ∀ x, X.Sound x → (Codec.rowTables.pack (queryRows (X.N x))).length ≤
      (4*widthFactor+(6*(orders+1)+7)+4)*(X.N x+1) := by
  have g : Grid (X.before n) := ⟨X.beforeInput n,h.atDirectory hp⟩
  have hb : BSize.Family Codec.rowTables queryRows := BSize.rows
  refine ⟨(fullWriter g).supply (f' := queryRows) ⟨l.low,?_,l.start⟩ hb,fun x hx ↦ rowSpace hx.large⟩
  intro x hx
  rw [rowSize]
  exact l.high x hx

end
end Cubes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
