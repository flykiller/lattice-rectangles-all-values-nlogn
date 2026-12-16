import FastPrepRescale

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


namespace Search
open Cells.Setup.Frame
variable {ι : Type} {E : α → ι → ℤ}
variable {t' : α → Array VecZ} {check : α → VecZ → Bool}
variable {d' a' b' i' j' : α → ℕ}
variable {test : VecZ → Bool} {D : Array VecZ} {a b d l : ℕ}

namespace Input

theorem upper (h : Input W t' check) : Num W.env (fun x ↦ ceiling (t' x).size) :=
  encoded (S := fun x ↦ ((t' x).size,(t' x).size)) h.size h.depthNum ⟨h.size,h.size⟩

theorem machine (h : Input W t' check) :
    OneLoop.Machine W (fun x ↦ depth (t' x)) (fun x i ↦ (word (check x) (t' x) i:ℤ)) := by
  obtain ⟨B,hB⟩ := (World.realize h.upper.val).narrow
  refine ⟨h.start.val,⟨B,?_⟩,?_,?_⟩
  · intro x hx i _
    exact World.smallNatLe (hB x hx) (small ..)
  · intro β U q i v _ hw
    exact h.guard v (i := i) hw
  · intro β U q i v _ hw
    exact (h.next v (i := i) hw).val

theorem writer (h : Input W t' check) :
    Writer W (fun x ↦ Codec.unsigned.pack (Box.rank (check x) (t' x)))
      (fun x ↦ precision (W.N x)) := by
  have g := h.machine
  have post : Writer W (fun x ↦ [(Box.rank (check x) (t' x):ℤ)])
      (fun x ↦ OneLoop.time (depth (t' x))+1) := by
    apply g.writer.mapOne g.narrow
    intro β U q v hw
    have r := read (v.number h.size) (show Num U.env (fun y ↦
      word (check (q y)) (t' (q y)) (depth (t' (q y)))) from hw)
    exact (r.1.left.eq (fun _ ↦ rank ..)).val
  obtain ⟨B,t⟩ := Scale.costOfLog (h.size.add (Num.const 1))
  apply post.rescale (2*B+3)
  intro x hx
  have hu : depth (t' x) ≤ B*precision (W.N x) := t x hx
  have := precisionPos (W.N x)
  rw [OneLoop.time,Nat.add_mul,Nat.mul_assoc]
  omega

end Input
end Search
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
