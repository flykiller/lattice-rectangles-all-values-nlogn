import FastPrepSlot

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

namespace Frame
variable {d : α → ℕ} {S : α → ℕ → Image} {cost uses : α → ℕ → ℕ}
  {guard body : Fragment} {L R C D : ℕ}

def indexed (X : Frame α) (j : ℕ) (S : α → ℕ → Image) :=
  fun x i ↦ Function.update (S x i) (X.slot j x) (i:ℤ)

def running (X : Frame α) (j : ℕ) (d : α → ℕ) (S : α → ℕ → Image) :=
  X.stage d (X.indexed j S)

def afterStep (X : Frame α) (j : ℕ) (d : α → ℕ) (S : α → ℕ → Image) :=
  X.running j d (fun x i ↦ S x (i+1))

theorem counter (hj : j < 2^31)
    (hd : Num (X.running j d S).world.env (fun y ↦ d y.1)) :
    Num (X.running j d S).world.env (fun y ↦ y.2.val) := by
  apply readIndex hj hd (fun y ↦ y.2.isLt.le)
  intro y _
  exact Function.update_self _ _ _

theorem counterTest (hj : j < 2^31)
    (hd : Num (X.guards d (X.indexed j S)).world.env (fun y ↦ d y.1)) :
    X.CanTest d (X.indexed j S) := by
  apply World.Codec.testLt _ hd
  apply readIndex hj hd (fun y ↦ Nat.le_of_lt_succ y.2.isLt)
  intro y _
  exact Function.update_self _ _ _

theorem counterNext (hj : j < 2^31)
    (hd : Num (X.afterStep j d S).world.env (fun y ↦ d y.1)) :
    (X.afterStep j d S).Builds (nextImage d (X.indexed j S)) (fun _ ↦ 1) := by
  have hi := counter (X := X) (S := fun x i ↦ S x (i+1)) (d := d) hj hd
  apply (setSlot (X := X.afterStep j d S) hj (hi.add (Num.const 1)).val).eq
  intro y _ i _ _
  simp only [putAt,afterStep,running,stage,indexed,slot,nextImage,Function.update_idem]

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
