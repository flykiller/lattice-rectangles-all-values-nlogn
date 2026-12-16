import FastPrepLoop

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

def slot (X : Frame α) (j : ℕ) (x : α) := base (X.N x)+j

theorem slotRoom (X : Frame α) (hj : j < 2^31) : X.Address (X.slot j) := by
  intro x hs
  have ha := hs.large
  have hb := (baseBelow _).trans hs.room
  unfold slot
  omega

theorem slotNum (X : Frame α) (j : ℕ) : Num X.world.env (X.slot j) :=
  ((((Num.const 2).mul X.input).add (Num.const 2)).add
    (X.input.div (Num.const 2))).add (Num.const j)

theorem readIndex (hj : j < 2^31) (hd : Num X.world.env d) (hp : ∀ x, p x ≤ d x)
    (he : ∀ x, X.Sound x → X.data x (X.slot j x) = (p x:ℤ)) :
    Num X.world.env p := by
  obtain ⟨D,h⟩ := (World.realize hd.val).narrow
  exact read (X.slotRoom hj) (X.slotNum j)
    ⟨D,fun x hx ↦ World.smallNatLe (h x hx) (hp x)⟩ he

theorem setSlot (hj : j < 2^31) (hf : Z X.world.env f) :
    X.Builds (X.putAt (X.slot j) f) (fun _ ↦ 1) :=
  write (X.slotRoom hj) (X.slotNum j) hf

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
