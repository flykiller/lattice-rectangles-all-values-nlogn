import FastPrepTabulate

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

namespace Image
open World
variable {e : Codec γ} {A : Array γ} {z : ℤ}

theorem prior (V : Image) (k : ℕ) (e : Codec γ) (hi : i+1 < A.size)
    (he : (e.pack (A[i]'(Nat.lt_of_succ_lt hi)))[j]? = some z) :
    V.linked k e A (i+1) (k+1+A.size+e.offset A i+j) = z := by
  rw [linkedEq V k e hi,Function.update_of_ne (by omega),wordsNext e (Nat.lt_of_succ_lt hi),
    append]
  exact inside he _ _

end Image

open World
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

def ItemWorld (X : Frame α) (n : α → ℕ) (e : Codec γ) (A : α → Array γ) :=
  (X.newLink n e A).before (position n e A)

def SmallItems (W : World α) (e : Codec γ) (A : α → Array γ) :=
  ∃ D, ∀ x, 2^32 ≤ W.N x → ∀ i (hi : i < (A x).size),
    ∀ z ∈ e.pack ((A x)[i]'hi), Width.Small (D*precision (W.N x)) z

theorem SmallItems.extend (h : SmallItems W e A) (v : Extends U W q) :
    SmallItems U e (fun y ↦ A (q y)) := by
  obtain ⟨D,d⟩ := h
  refine ⟨D,?_⟩
  intro y
  rw [v.size]
  exact d _

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
