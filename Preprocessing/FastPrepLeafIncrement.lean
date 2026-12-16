import FastPrepLeafRotation

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 165000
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

variable {a b : α → Fin orders → VecZ}

theorem dot (ha : ∀ i, V (env W) (fun x ↦ a x i)) (hb : ∀ i, V (env W) (fun x ↦ b x i)) :
    V (env W) (fun x ↦ Fixed.dotZ (a x) (b x)) := by
  apply (V.dot (u := a) (v := b) ha hb).eq
  intro x
  simp only [Interp.dot,Fixed.dotZ,List.sum_ofFn]

theorem project (g : Cubes.Grid W) (hi : Num W.env i') (t : Z (env W) f) (p : Bool) (d : ℕ) :
    Z (env W) (fun x ↦ Fixed.projectZ
      (LeafBank.inputWidth matrixBits orders (W.N x)+LeafBank.phaseWidth matrixBits orders (W.N x))
      (LeafBank.keepWidth matrixBits orders (W.N x)) orders (Short.width (W.N x)) (i' x) d p
      (f x)) := by
  have r := (number hi).val
  have s : Z (env W) (fun x ↦ if p then (i' x:ℤ) else 1) := by
    cases p
    · exact Z.const 1
    · exact r
  have u := ((t.mul s).mul (r.pow d)).mul (keep g).val
  have v := ((inWidth g).add (phaseWidth g)).val
  exact u.round ((v.mul (Num.const orders).val).mul ((number (side g)).val.pow d))

theorem increment (g : Cubes.Grid W) (hi : Num W.env i')
    (ha : ∀ i, V (env W) (fun x ↦ a x i)) (hb : ∀ i, V (env W) (fun x ↦ b x i))
    (p : Bool) (d : ℕ) :
    V (env W) (fun x ↦ Fixed.increment
      (LeafBank.inputWidth matrixBits orders (W.N x)+LeafBank.phaseWidth matrixBits orders (W.N x))
      (LeafBank.keepWidth matrixBits orders (W.N x)) (Short.width (W.N x)) (i' x) d p false
      (a x) (b x)) := by
  have t := dot (a := a) (b := b) ha hb
  exact ⟨project g hi t.re p d,project g hi t.im p d⟩

theorem step (g : Data W P') (hi : Num W.env i') (hb : ∀ x, i' x ≤ leafM (W.N x))
    (w p : Bool) (d j : ℕ) :
    V (env W) (fun x ↦ LeafBank.step matrixBits orders (W.N x) (LeafBank.values (W.N x) w)
      (LeafBank.phases orders (phaseBits (W.N x))) (P' x) p d j (i' x)) := by
  have t := increment g.toGrid hi
    (a := fun x a ↦ LeafBank.values (W.N x) w (P' x) (i' x) a.val)
    (b := fun x ↦ LeafBank.readPhase orders (LeafBank.phases orders (phaseBits (W.N x))) d)
    (fun a ↦ values g hi hb a w) (rotation g.toGrid d) p (d-j)
  apply (V.select (scalar (near g hi)) (V.const 0) t).eq
  intro x
  simp only [LeafBank.step]
end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
