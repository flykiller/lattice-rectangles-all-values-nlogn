import FastPrepLeafKeys

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 122000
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

theorem writeC (g : Cubes.Grid W) (large : ∀ x, 2^32 ≤ W.N x)
    (h₁ : Z W.env a₁) (h₂ : Z W.env a₂)
    (s₁ : ∀ x, a₁ x ∈ axisZ (spanA (W.N x))) (s₂ : ∀ x, a₂ x ∈ axisZ (spanB (W.N x)))
    (w : Bool) :
    Frame.Writer W (fun x ↦ cacheC.pack (indexB w (a₁ x) (W.N x) (a₂ x)))
      (fun x ↦ costC (W.N x)) := by
  apply Frame.Writer.axis (e := Codec.leaf) (f' := fun x ↦ indexC w (a₁ x) (a₂ x))
    (c' := leafTime) (fun x ↦ lenIndexC w (a₁ x) (a₂ x)) (leafNum g) (lastSpan g)
  intro β U q i v hi hs
  have t := data (g.extend v) (fun y ↦ by rw [v.size]; exact large _)
    (v.scalar h₁) (v.scalar h₂) hi
    (fun y ↦ by rw [v.size]; exact s₁ _) (fun y ↦ by rw [v.size]; exact s₂ _) hs
  exact leafWriter t w

theorem measureC (g : Cubes.Grid W) : Num W.env (fun x ↦ lenC (W.N x)) :=
  Frame.arrLenNum (Frame.axisNum (lastSpan g)) (leafNum g)

theorem writeB (g : Cubes.Grid W) (large : ∀ x, 2^32 ≤ W.N x)
    (h₁ : Z W.env a₁) (s₁ : ∀ x, a₁ x ∈ axisZ (spanA (W.N x))) (w : Bool) :
    Frame.Writer W (fun x ↦ cacheB.pack (indexA w (W.N x) (a₁ x)))
      (fun x ↦ costB (W.N x)) := by
  apply Frame.Writer.axis (e := cacheC) (f' := fun x ↦ indexB w (a₁ x)) (s' := spanB)
    (c' := costC) (fun x ↦ lenIndexB w (a₁ x)) (measureC g) (Num.const 16385)
  intro β U q i v hi hs
  exact writeC (g.extend v) (fun y ↦ by rw [v.size]; exact large _)
    (v.scalar h₁) hi (fun y ↦ by rw [v.size]; exact s₁ _) hs w

theorem measureB (g : Cubes.Grid W) : Num W.env (fun x ↦ lenB (W.N x)) :=
  Frame.arrLenNum (Num.const (axisCount 16385)) (measureC g)

theorem material (N : ℕ) (w : Bool) :
    LeafBank.material N w = axisStore (spanA N) (indexA w N) := by
  simp only [LeafBank.material,LeafBank.build,Catalogue.bitsEq,LeafBank.cache,LeafBank.phaseEq]
  unfold spanA indexA spanB indexB spanC indexC LeafBank.stored key LeafBank.values
  rfl

theorem length (N : ℕ) (w : Bool) :
    (Codec.cache.pack (LeafBank.material N w)).length = cacheLen N := by
  rw [material]
  exact Frame.axisLength (e := cacheB) (spanA N) (lenIndexA w N)

theorem writeA (g : Cubes.Grid W) (large : ∀ x, 2^32 ≤ W.N x) (w : Bool) :
    Frame.Writer W (fun x ↦ Codec.cache.pack (LeafBank.material (W.N x) w))
      (fun x ↦ cacheTime (W.N x)) := by
  refine (Frame.Writer.axis (e := cacheB) (f' := fun _ ↦ indexA w) (c' := costB)
    (fun _ ↦ lenIndexA w) (measureB g) (firstSpan g) ?_).eq ?_
  · intro β U q i v hi hs
    exact writeB (g.extend v) (fun y ↦ by rw [v.size]; exact large _) hi hs w
  · intro x
    rw [material]
    rfl
end
end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
