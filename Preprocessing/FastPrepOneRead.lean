import FastPrepOneMap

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

variable {d : α → ℕ} {a' : α → ℕ → ℤ}

namespace OneLoop
variable {b : α → ℕ} {S : α → ℕ → ℤ}

def trace (X : Frame α) (n : α → ℕ) (S : α → ℕ → ℤ) (x : α) (i : ℕ) :=
  Function.update (X.data x) (n x) (S x i)

def board (X : Frame α) (n d : α → ℕ) (S : α → ℕ → ℤ) :=
  X.stage d (trace X n S)

def position (n d : α → ℕ) (y : Step d) := n y.1
def value (S : α → ℕ → ℤ) (d : α → ℕ) (y : Step d) := S y.1 y.2.val

theorem prior (X : Frame α) (n d : α → ℕ) (S : α → ℕ → ℤ) :
    Extends ((board X n d S).before (position n d)) (X.before n) Sigma.fst := by
  refine advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ le_rfl) ?_
  intro y _ i hi
  exact Function.update_of_ne (Nat.ne_of_lt hi) _ _

theorem placed (l : X.Located n (fun _ ↦ 1)) (d : α → ℕ) (S : α → ℕ → ℤ) :
    (board X n d S).Located (position n d) (fun _ ↦ 1) :=
  ⟨fun y hy ↦ l.low y.1 ⟨hy.large,hy.room⟩,fun y hy ↦ l.high y.1 ⟨hy.large,hy.room⟩,
    (prior X n d S).number l.start⟩

theorem priorFull (l : X.Located n (fun _ ↦ 1)) (d : α → ℕ) (S : α → ℕ → ℤ) :
    Extends (board X n d S).world (X.before n) Sigma.fst :=
  (placed l d S).full.trans (prior X n d S)

theorem readCell (l : X.Located n (fun _ ↦ 1))
    (h : (board X n d S).world.Narrow (value S d)) :
    Z (board X n d S).world.env (value S d) := by
  have t := placed l d S
  apply read (t.address (fun _ ↦ by decide)) (t.full.number t.start) h
  intro y _
  exact Function.update_self ..

theorem changeCell (l : X.Located n (fun _ ↦ 1))
    (h : Z (board X n d S).world.env (fun y ↦ S y.1 (y.2.val+1))) :
    (board X n d S).Builds (nextImage d (trace X n S)) (fun _ ↦ 1) := by
  have t := placed l d S
  apply (write (t.address (fun _ ↦ by decide)) (t.full.number t.start) h).eq
  intro y _ i _ _
  exact congrFun (Function.update_idem ..) i

end OneLoop
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
