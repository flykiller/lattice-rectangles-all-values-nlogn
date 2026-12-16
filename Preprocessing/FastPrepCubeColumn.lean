import FastPrepExactSample

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 130000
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

noncomputable def vectorLength := orders+orders*2+1

theorem fixedVector : Frame.FixedWidth Codec.column vectorLength :=
  Frame.FixedWidth.vec.fixed orders

structure Indices (W : World α) (a' i' j' : α → ℕ) : Prop where
  scale : Num W.env a'
  left : Num W.env i'
  right : Num W.env j'
  scaleLe : ∀ x, a' x ≤ precision (W.N x)
  leftLe : ∀ x, i' x ≤ 514*Short.radius (W.N x)
  rightLe : ∀ x, j' x ≤ 514*Short.radius (W.N x)

theorem Indices.extend (g : Indices W a' i' j') (v : Frame.Extends U W q) :
    Indices U (fun y ↦ a' (q y)) (fun y ↦ i' (q y)) (fun y ↦ j' (q y)) :=
  ⟨v.number g.scale,v.number g.left,v.number g.right,
    fun y ↦ by rw [v.size]; exact g.scaleLe _,
    fun y ↦ by rw [v.size]; exact g.leftLe _,
    fun y ↦ by rw [v.size]; exact g.rightLe _⟩

noncomputable def col (W : World α) (a' i' j' : α → ℕ) (l : ℕ) (w : Bool) (x : α) :=
  CyclicRow.column orders (W.N x) (a' x) (i' x) (j' x) l rfl w

theorem size (W : World α) (a' i' j' : α → ℕ) (l : ℕ) (w : Bool) (x : α) :
    (col W a' i' j' l w x).size = (W.N x).sqrt+1 := by
  rw [col,CyclicRow.column,(Build.fillSpec ..).1,scanSize]

theorem small (g : Indices W a' i' j') (hl : l = 1 ∨ l = 2) (w : Bool) :
    Frame.SmallItems W Codec.column (col W a' i' j' l w) := by
  have hw := BSize.Linear.bit.mul WidthProof.factor
  obtain ⟨D,d⟩ := BSize.cost (LogWidth.fixed orders) (hw.power.add (LogWidth.fixed 2))
  apply Frame.SmallItems.ofGet (z := 0)
  refine ⟨D,?_⟩
  intro x hx i hi
  rw [size] at hi
  apply Enclosed.width
  apply Enclosed.up _ (d _ hx)
  apply BSize.vecColumn
  intro t
  have h := (Width.columnFits rfl (g.scaleLe x) (g.leftLe x)
    (g.rightLe x) (Nat.le_of_lt_succ hi) hl w t).1
  exact Width.vector h (WidthProof.sizes hx).row

end Cubes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
