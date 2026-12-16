import FastPrepStream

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

variable {deflt : γ}

theorem Stream.cell (h : Stream (X.before n) e deflt A t) (hf : FixedWidth e k)
    (pl : X.Plan n e A) :
    (X.newLink n e A).Saves (position n e A) (fun y ↦ e.pack (item A y))
      (fun y ↦ t y.1 + 1) := by
  let b := fun y : Item A ↦ y.2.val < 1
  let _ : ∀ y, Decidable (b y) := fun y ↦ Nat.decLt y.2.val 1
  have v := Plan.valueView (X := X) (n := n) (e := e) (A := A)
  apply Saves.cases (b := b) (t := fun y ↦ t y.1) (pl.locatedItem (hf.links pl))
    (World.Codec.testLt pl.itemNumber (Num.const 1))
  · apply (h.first.extend (v.pull (Subtype.val (p := b)))).eq
    intro y
    have hu : y.val.2.val < 1 := y.property
    rw [← show y.val.2.val = 0 by omega,getAt y.val.2.isLt]
    rfl
  · have hi := (World.pullNum pl.itemNumber (Subtype.val (p := fun y ↦ ¬b y))).sub (Num.const 1)
    apply h.successor hf pl hi
    intro y
    have hu : ¬ y.val.2.val < 1 := y.property
    omega

theorem Stream.writer (h : Stream W e deflt A t) (hf : FixedWidth e k) :
    Writer W (fun x ↦ e.arrayWords (A x)) (fun x ↦ (t x+4)*(A x).size+1) := by
  have s := h.size
  refine ⟨((s.add (s.mul (Num.const k))).add (Num.const 1)).eq
    (fun x ↦ (hf.length (A x)).symm),?_⟩
  intro β Y q p v l
  let B := fun y ↦ A (q y)
  have pl : Y.Plan p e B := ⟨l,v.number s⟩
  apply pl.array (cost := fun y _ ↦ t (q y)+1) (uses := fun y i ↦ (t (q y)+4)*i)
    (hf.links pl) ((h.extend v).cell hf pl)
  intro y _ i _
  rw [Nat.mul_succ,Nat.add_comm]
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
