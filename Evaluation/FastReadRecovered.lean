import FastReadActual
import FastReadAnswer

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

namespace Directory
open Calc RegularCount
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Transfer.line
  LeafBank.material RadialNode.nodes Radial.points RegData.sample queryRows queryTree
  RadialNode.prepare Calc.samples answer

theorem recovered (D : ℕ) :
    Calc.Sources (context D).env (context D).N Args.s Args.l Args.r :=
  ⟨(sizes D).grid,leftArg D,rightArg D,seeds D,fun w p ↦ (interval D w p).1,
    fun w p ↦ (interval D w p).2⟩

theorem values (D : ℕ) :
    Outputs (context D).env (fun x ↦ twenty (answer x.N x.s x.l x.r)) :=
  (recovered D).formulas

theorem code (D : ℕ) :
    ∃ (u : Fragment) (L C : ℕ), (context D).Computes Args.s Args.l Args.r u L C :=
  World.sources (recovered D)

end Directory
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
