import FastPrepShift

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


def limit (X : Frame α) (x : α) := (X.N x).sqrt
def attempts (X : Frame α) := X.indexed 0 (fun x _ ↦ X.data x)
def rooted (X : Frame α) := X.change (fun x ↦ X.attempts x (X.limit x))

theorem trialIndex (X : Frame α) :
    Num (X.guards X.limit X.attempts).world.env (fun y ↦ y.2.val) := by
  apply readIndex (j := 0) (by decide) (X.guards X.limit X.attempts).input
  · exact fun y ↦ (Nat.le_of_lt_succ y.2.isLt).trans (Nat.sqrt_le_self _)
  · exact fun _ _ ↦ Function.update_self _ _ _

theorem trialTest (X : Frame α) : X.CanTest X.limit X.attempts := by
  have hi := X.trialIndex.add (Num.const 1)
  have he := (X.guards X.limit X.attempts).input.add (Num.const 1)
  apply (World.Codec.testLt (hi.mul hi) he).eq
  intro y
  have h : (y.2.val+1)*(y.2.val+1) < X.N y.1+1 ↔ y.2.val < X.limit y.1 := by
    rw [Nat.lt_succ_iff,← Nat.le_sqrt,limit]
    rfl
  change (if (y.2.val+1)*(y.2.val+1) < X.N y.1+1 then (1:ℤ) else 0) = _
  simp only [h]

theorem trialStep (X : Frame α) :
    (X.stage X.limit X.attempts).Builds (nextImage X.limit X.attempts) (fun _ ↦ 1) := by
  let Y := X.stage X.limit X.attempts
  have hi : Num Y.world.env (fun y ↦ y.2.val) := by
    apply readIndex (j := 0) (by decide) Y.input
    · exact fun y ↦ y.2.isLt.le.trans (Nat.sqrt_le_self _)
    · exact fun _ _ ↦ Function.update_self _ _ _
  apply (setSlot (X := Y) (j := 0) (by decide) (hi.add (Num.const 1)).val).eq
  intro y _ i _ _
  simp only [Y,stage,putAt,slot,attempts,indexed,nextImage,Function.update_idem]

theorem findRoot (X : Frame α) : X.Builds X.rooted.data (fun x ↦ 2*X.limit x+1) := by
  let Y := X.change (X.putAt (X.slot 0) (fun _ ↦ 0))
  have hd := loopFixed (X := Y) (S := X.attempts) (d := X.limit) (t := fun _ ↦ 1)
    (fun _ ↦ rfl) X.trialTest X.trialStep
  exact (setSlot (X := X) (j := 0) (by decide) (Z.const 0)).compose hd
    (fun _ _ ↦ Nat.succ_pos _) (fun _ _ ↦ le_rfl)

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
