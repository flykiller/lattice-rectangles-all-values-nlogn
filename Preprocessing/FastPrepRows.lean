import FastPrepLocated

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
variable {e : Codec γ} {A : α → Array γ}


def countOf (A : α → Array γ) (x : α) := (A x).size

abbrev Item (A : α → Array γ) := Step (countOf A)

def item (A : α → Array γ) (y : Item A) := (A y.1)[y.2.val]'y.2.isLt

def position (n : α → ℕ) (e : Codec γ) (A : α → Array γ) (y : Item A) :=
  n y.1+1+(A y.1).size+e.offset (A y.1) y.2

structure Plan (X : Frame α) (n : α → ℕ) (e : Codec γ) (A : α → Array γ) : Prop
    extends X.Located n (fun x ↦ (e.arrayWords (A x)).length) where
  size : Num (X.before n).env (countOf A)

def rows (X : Frame α) (n : α → ℕ) (e : Codec γ) (A : α → Array γ) :=
  fun x ↦ (X.data x).arrayState (n x) e (A x)

def partialRows (X : Frame α) (n : α → ℕ) (e : Codec γ) (A : α → Array γ) :=
  X.stage (countOf A) (X.rows n e A)

def newLink (X : Frame α) (n : α → ℕ) (e : Codec γ) (A : α → Array γ) :=
  (X.partialRows n e A).change
    (fun y ↦ (X.data y.1).linked (n y.1) e (A y.1) y.2)

def newItem (X : Frame α) (n : α → ℕ) (e : Codec γ) (A : α → Array γ) :=
  (X.partialRows n e A).change
    (fun y ↦ (X.data y.1).added (n y.1) e (A y.1) y.2)

theorem rowsKeep (X : Frame α) (n : α → ℕ) (e : Codec γ) (A : α → Array γ)
    (x : α) (j : ℕ) (hi : i < n x) : X.rows n e A x j i = X.data x i := by
  rw [rows,Image.arrayState,Function.update_of_ne hi.ne,
    Image.outside _ _ _ (by omega),Image.outside _ _ _ (by omega)]

theorem newLinkKeep (X : Frame α) (n : α → ℕ) (e : Codec γ) (A : α → Array γ)
    (y : Item A) (hi : i < n y.1) : (X.newLink n e A).data y i = X.data y.1 i := by
  simp only [newLink,change,Image.linked]
  rw [Function.update_of_ne (by omega : i ≠ n y.1+1+y.2)]
  exact X.rowsKeep _ _ _ _ _ hi

theorem newItemKeep (X : Frame α) (n : α → ℕ) (e : Codec γ) (A : α → Array γ)
    (y : Item A) (hi : i < n y.1) : (X.newItem n e A).data y i = X.data y.1 i := by
  simp only [newItem,change,Image.added]
  rw [Image.outside _ _ _ (by omega)]
  exact X.newLinkKeep _ _ _ _ hi

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
