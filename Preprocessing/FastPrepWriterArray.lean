import FastPrepWriterPair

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
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

theorem Writer.fixedArray {cost uses : α → ℕ → ℕ}
    (h : FixedWidth e k) (s : Num W.env (countOf A))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (hi : ∀ y, i y < (A (q y)).size) →
      Writer U (fun y ↦ e.pack ((A (q y))[i y]'(hi y))) (fun y ↦ cost (q y) (i y)))
    (he : ∀ x, 2^32 ≤ W.N x → ∀ i < (A x).size, cost x i + 3 + uses x i ≤ uses x (i+1)) :
    Writer W (fun x ↦ e.arrayWords (A x)) (fun x ↦ uses x (A x).size+1) := by
  refine ⟨((s.add (s.mul (Num.const k))).add (Num.const 1)).eq
    (fun x ↦ (h.length (A x)).symm),?_⟩
  intro β Y q p v l
  let B := fun y ↦ A (q y)
  have pl : Y.Plan p e B := ⟨l,v.number s⟩
  have ext := Plan.valueView (X := Y) (n := p) (e := e) (A := B)
  have ho := h.links pl
  apply pl.array (cost := fun y ↦ cost (q y)) (uses := fun y ↦ uses (q y)) ho
  · exact (step (ext.trans v) pl.itemNumber (fun y ↦ y.2.isLt)).save (pl.locatedItem ho)
  · intro y hy
    exact he _ (by rw [← v.size]; exact hy.large)

theorem Writer.each {deflt : γ} (h : FixedWidth e k) (s : Num W.env (countOf A))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < (A (q y)).size) →
      Writer U (fun y ↦ e.pack ((A (q y)).getD (i y) deflt)) (fun y ↦ t (q y))) :
    Writer W (fun x ↦ e.arrayWords (A x)) (fun x ↦ (t x+3)*(A x).size+1) := by
  apply fixedArray (cost := fun x _ ↦ t x) (uses := fun x i ↦ (t x+3)*i) h s
  · intro β U q i v hi hl
    apply (step v hi hl).eq
    intro y
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem (hl y),Option.getD_some]
  · intro x _ i _
    rw [Nat.mul_succ,Nat.add_comm]

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
