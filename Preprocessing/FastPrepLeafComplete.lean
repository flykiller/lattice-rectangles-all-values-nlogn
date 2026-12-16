import FastPrepLeafVolume

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 160000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Leaves
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {P' : α → LeafKey}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  LeafBank.values LeafBank.stored LeafBank.material LeafBank.expCode LeafBank.scaleDepth

open Cells.Setup.Frame (axisCount arrLen arrTime)
variable {a₁ a₂ a₃ : α → ℤ}
noncomputable section

attribute [local irreducible] volume cacheLen cacheTime budget

theorem space (hn : 2^32 ≤ N) (w : Bool) :
    (Codec.cache.pack (LeafBank.material N w)).length ≤ (13+orders+orders*(11*orders)+6)*budget*(N+1) := by
  rw [length,Nat.mul_assoc]
  exact (volumeSize N).trans (Nat.mul_le_mul_left _ (volumeBound hn))

theorem time (hn : 2^32 ≤ N) :
    cacheTime N ≤ (9+orders*(13*orders+2)+12)*budget*(N+1)*precision N := by
  rw [Nat.mul_assoc _ (N+1),Nat.mul_assoc _ budget,← Nat.mul_assoc budget]
  exact (volumeTime N).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (volumeBound hn)))

theorem fullWriter (g : Cubes.Grid W) (w : Bool) :
    Frame.Writer W (fun x ↦ Codec.cache.pack (LeafBank.material (W.N x) w))
      (fun x ↦ (9+orders*(13*orders+2)+12)*budget*(W.N x+1)*precision (W.N x)) := by
  apply Frame.Writer.onLarge
  have t : Cubes.Grid (Frame.big W) :=
    ⟨World.pullNum g.input Subtype.val,World.pullNum g.root Subtype.val⟩
  exact (writeA t (fun x ↦ x.property) w).bound (fun _ hx ↦ time hx)

theorem program (h : X.HasRoot) (hp : ∀ x, X.Sound x → divisionSpace (X.N x) ≤ n x)
    (l : X.Located n (fun x ↦ cacheLen (X.N x))) (w : Bool) :
    X.Supplies n Codec.cache (fun x ↦ LeafBank.material (X.N x) w)
      (fun x ↦ (9+orders*(13*orders+2)+12)*budget*(X.N x+1)*precision (X.N x)) ∧
    ∀ x, X.Sound x → (Codec.cache.pack (LeafBank.material (X.N x) w)).length ≤
      (13+orders+orders*(11*orders)+6)*budget*(X.N x+1) := by
  have g : Cubes.Grid (X.before n) := ⟨X.beforeInput n,h.atDirectory hp⟩
  refine ⟨(fullWriter g w).supply (f' := fun N ↦ LeafBank.material N w)
    ⟨l.low,?_,l.start⟩ (BSize.cache w),fun x hx ↦ space hx.large w⟩
  intro x hx
  rw [length]
  exact l.high x hx

end
end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
