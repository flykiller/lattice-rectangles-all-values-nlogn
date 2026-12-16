import FastPrepAxis

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 107000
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

def spanA (N : ℕ) := 8193*Short.radius N^3
def spanB (_ : ℕ) := 16385
def spanC (N : ℕ) := 16385*Short.radius N^5
def key (N : ℕ) (x y z : ℤ) := ((x,y),(z,Short.vertical N (Short.width N)))

theorem firstSpan (g : Cubes.Grid W) : Num W.env (fun x ↦ spanA (W.N x)) :=
  (Num.const 8193).mul ((Scale.radius g.input).pow 3)

theorem lastSpan (g : Cubes.Grid W) : Num W.env (fun x ↦ spanC (W.N x)) :=
  (Num.const 16385).mul ((Scale.radius g.input).pow 5)

theorem data (g : Cubes.Grid W) (large : ∀ x, 2^32 ≤ W.N x)
    (h₁ : Z W.env a₁) (h₂ : Z W.env a₂) (h₃ : Z W.env a₃)
    (s₁ : ∀ x, a₁ x ∈ axisZ (spanA (W.N x))) (s₂ : ∀ x, a₂ x ∈ axisZ (spanB (W.N x)))
    (s₃ : ∀ x, a₃ x ∈ axisZ (spanC (W.N x))) :
    Data W (fun x ↦ key (W.N x) (a₁ x) (a₂ x) (a₃ x)) := by
  have t := (Scale.sizes g.input g.root (Num.const 0)).grid
  refine ⟨g,⟨h₁,h₂⟩,⟨h₃,t.vertical (side g)⟩,large,?_⟩
  intro x
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨s₁ x,s₂ x⟩,
    Finset.mem_product.mpr ⟨s₃ x,Finset.mem_singleton.mpr (LeafBank.verticalEq _)⟩⟩

def cacheC := Codec.leaf.array Codec.blank
def cacheB := cacheC.array #[]
def indexC (w : Bool) (x y : ℤ) (N : ℕ) (z : ℤ) := LeafBank.stored N w (key N x y z)
def indexB (w : Bool) (x : ℤ) (N : ℕ) (y : ℤ) := axisStore (spanC N) (indexC w x y N)
def indexA (w : Bool) (N : ℕ) (x : ℤ) := axisStore (spanB N) (indexB w x N)

def lenC (N : ℕ) := arrLen (axisCount (spanC N)) (leafLen N)
def lenB (N : ℕ) := arrLen (axisCount (spanB N)) (lenC N)
def cacheLen (N : ℕ) := arrLen (axisCount (spanA N)) (lenB N)

def costC (N : ℕ) := arrTime (axisCount (spanC N)) (leafTime N)
def costB (N : ℕ) := arrTime (axisCount (spanB N)) (costC N)
def cacheTime (N : ℕ) := arrTime (axisCount (spanA N)) (costB N)

theorem lenIndexC (w : Bool) (x y : ℤ) (N : ℕ) (z : ℤ) :
    (Codec.leaf.pack (indexC w x y N z)).length = leafLen N := leafSize _ _ _

theorem lenIndexB (w : Bool) (x : ℤ) (N : ℕ) (y : ℤ) :
    (cacheC.pack (indexB w x N y)).length = lenC N :=
  Frame.axisLength _ (lenIndexC w x y N)

theorem lenIndexA (w : Bool) (N : ℕ) (x : ℤ) :
    (cacheB.pack (indexA w N x)).length = lenB N :=
  Frame.axisLength _ (lenIndexB w x N)

end
end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
