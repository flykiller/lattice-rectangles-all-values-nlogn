import FastReadInterval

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
  LeafBank.material RadialNode.nodes Radial.points RegData.sample

theorem short (N : ℕ) (w p : Bool) : Route.ShortLayers (queryTree w p N).layers := by
  obtain ⟨hl,hm,hh⟩ :=
    Level.depth Transfer.line (Direct.bits N) (coeffBits N+2) N w p (RadialNode.nodes N)
  exact ⟨fun i j ↦ (hh i j).1,fun i j ↦ (hm i j).1.trans (by decide : 2 ≤ 3),
    fun i j ↦ (hl i j).1.trans (by decide : 1 ≤ 3)⟩

theorem kernel (D : ℕ) : Route.Prepared (Args.N (D:=D)) (fun x ↦ (queryRows x.N).kernel) :=
  fun _ ↦ rfl

attribute [local irreducible] queryRows queryTree

theorem interval (D : ℕ) (w p : Bool) :
    let E := (context D).env
    let T := fun x : Args D ↦ Radial.points x.N
    let data := fun x : Args D ↦ Calc.samples x.N x.s x.l x.r w p
    Calc.Endpoint E id Build.Q Args.N Args.s T (fun x ↦ (data x).1) ∧
    Calc.Endpoint E id Build.Q Args.N Args.s T (fun x ↦ (data x).2) := by
  exact Route.interval (sizes D) (tree D w p) (fun x ↦ short x.N w p)
    (points D) (rows D) (kernel D) (leftArg D) (rightArg D) p id Build.Q

end Directory
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
