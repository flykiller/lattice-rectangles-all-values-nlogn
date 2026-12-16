import FastPrepCubeProgram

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


namespace Leaves
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {P' : α → LeafKey}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  LeafBank.values LeafBank.stored LeafBank.material LeafBank.expCode LeafBank.scaleDepth

structure Data (W : World α) (P : α → LeafKey) : Prop extends Cubes.Grid W where
  left : V W.env (fun x ↦ (P x).1)
  right : V W.env (fun x ↦ (P x).2)
  large : ∀ x, 2^32 ≤ W.N x
  keys : ∀ x, P x ∈ leafKeys (W.N x)

theorem Data.extend (h : Data W P') (v : Frame.Extends U W q) :
    Data U (fun y ↦ P' (q y)) :=
  ⟨h.toGrid.extend v,⟨v.scalar h.left.re,v.scalar h.left.im⟩,
    ⟨v.scalar h.right.re,v.scalar h.right.im⟩,
    fun y ↦ by rw [v.size]; exact h.large _,fun y ↦ by rw [v.size]; exact h.keys _⟩

theorem side (g : Cubes.Grid W) : Num W.env (fun x ↦ Short.width (W.N x)) :=
  Scale.width g.root 2

theorem mesh (g : Cubes.Grid W) : Num W.env (fun x ↦ LeafBank.mesh (W.N x)) :=
  (Num.const 16384).mul ((Scale.radius g.input).pow 3)

theorem denominator (g : Cubes.Grid W) : Z W.env (fun x ↦ Short.den (W.N x)) :=
  ((Z.const 16384).mul ((Scale.radius g.input).val.pow 3)).mul (side g).val

theorem numerator (g : Data W P') (hi : Num W.env i') :
    Z W.env (fun x ↦ Short.numAt (W.N x) (P' x) (i' x)) :=
  (g.left.re.mul (side g.toGrid).val).add (g.right.re.mul hi.val)

theorem lift (g : Data W P') (hi : Num W.env i') :
    Z W.env (fun x ↦ Short.liftAt (W.N x) (P' x) (i' x)) :=
  (numerator g hi).round (denominator g.toGrid)

theorem near (g : Data W P') (hi : Num W.env i') :
    Flag W.env (fun x ↦ Short.near (W.N x) (P' x) (i' x)) := by
  have a := ((numerator g hi).sub ((lift g hi).mul (denominator g.toGrid))).abs
  have b := ((Z.const 32).mul (Scale.radius g.input).val).mul (side g.toGrid).val
  apply (Z.select (b.lt a) (Z.const 0) (Z.const 1)).eq
  intro x
  simp only [Short.near,decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
