import FastPrepUniform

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

theorem Writer.regular (h : ∀ x, UniformWidth e (A x) (r x))
    (hr : Num W.env r) (s : Num W.env (countOf A))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (hi : ∀ y, i y < (A (q y)).size) →
      Writer U (fun y ↦ e.pack ((A (q y))[i y]'(hi y))) (fun y ↦ t (q y))) :
    Writer W (fun x ↦ e.arrayWords (A x)) (fun x ↦ (t x+3)*(A x).size+1) := by
  refine ⟨((s.add (s.mul hr)).add (Num.const 1)).eq (fun x ↦ (h x).length.symm),?_⟩
  intro β Y q p v l
  let B := fun y ↦ A (q y)
  have pl : Y.Plan p e B := ⟨l,v.number s⟩
  have ext := Plan.valueView (X := Y) (n := p) (e := e) (A := B)
  have ho := UniformWidth.links (fun y ↦ h (q y)) pl (v.number hr)
  apply pl.array (cost := fun y _ ↦ t (q y)) (uses := fun y i ↦ (t (q y)+3)*i) ho
  · exact (step (ext.trans v) pl.itemNumber (fun y ↦ y.2.isLt)).save (pl.locatedItem ho)
  · intro y _ i _
    rw [Nat.mul_succ,Nat.add_comm]

theorem Writer.tabulate {f' : (x : α) → Fin (n x) → γ}
    (h : ∀ x i, (e.pack (f' x i)).length = r x) (hr : Num W.env r) (s : Num W.env n)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (hi : ∀ y, i y < n (q y)) →
      Writer U (fun y ↦ e.pack (f' (q y) ⟨i y,hi y⟩)) (fun y ↦ t (q y))) :
    Writer W (fun x ↦ e.arrayWords (Array.ofFn (f' x))) (fun x ↦ (t x+3)*n x+1) := by
  let A := fun x ↦ Array.ofFn (f' x)
  have hs : Num W.env (countOf A) := s.eq (by intro; simp only [A,countOf,Array.size_ofFn])
  apply Writer.bound (t := fun x ↦ (t x+3)*(A x).size+1)
  · apply Writer.regular (fun x ↦ UniformWidth.ofFn (h x)) hr hs
    intro β U q i v hi hl
    have hu : ∀ y, i y < n (q y) := fun y ↦ by simpa only [A,Array.size_ofFn] using hl y
    apply (step v hi hu).eq
    intro y
    simp only [Array.getElem_ofFn]
  · intro x _
    rw [show (A x).size = n x from Array.size_ofFn]
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
