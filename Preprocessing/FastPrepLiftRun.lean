import FastPrepPriorEmit

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 195000
attribute [local irreducible] Level.prepare Level.slots Level.width Transfer.localSize Transfer.rep
  Direction.store Direction.table

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Lift
open Cells.Setup.Frame Transfer
variable {d D u₀ b l z : ℕ} {u' d' e' i' j' s' m' l' r' : α → ℕ}

variable {ι : Type} {E : α → ι → ℤ}
variable {v' z' : α → VecZ} {A : α → NodesZ} {b' : α → ℕ}

variable {w' p' : Bool} {C' : α → ChildZ} {T' : α → Level.BankZ}

variable {P' Q' : α → Transfer.Pile} {x' y' : α → ℕ × Transfer.Coeffs}

variable {R : α → Level.RowZ}

noncomputable def bank (N d D : ℕ) (w p : Bool) (C : ChildZ) :=
  Level.stage Transfer.line (Direct.bits N) (coeffBits N+2) N d D w p (RadialNode.nodes N) C

theorem bankEq (N d D : ℕ) (w p : Bool) (C : ChildZ) :
    bank N d D w p C = Line.scan #[] (advance N d D w p C) (N.sqrt/d) :=
  Level.fillEq _ _

theorem bankSize (N d D : ℕ) (w p : Bool) (C : ChildZ) :
    (bank N d D w p C).size = N.sqrt/d+1 := by rw [bankEq,Line.scanSize]

def rowTime (N d : ℕ) := arrTime (Level.slots N d) (precision N)

theorem Stage.sequence (h : Stage W d' e' u' w' C' k) (p : Bool) :
    Sequential W (Codec.pile.array []) #[]
      (fun x ↦ bank (W.N x) (d' x) (e' x) w' p (C' x))
      (fun x ↦ rowTime (W.N x) (d' x)) := by
  constructor
  · exact ((h.root.div h.down).add (Num.const 1)).eq (fun x ↦ (bankSize ..).symm)
  · have g := (Frame.Fields.single (W := W) (Z.const 0)).writer.emit
    apply Emits.bound (t := fun _ ↦ 1)
    · apply g.eq
      intro x
      rw [bankEq,scanZero]
      rfl
    · intro x _
      unfold rowTime arrTime
      omega
  · intro β U q i v hi ht b
    have hu : ∀ y, i y < (U.N y).sqrt / d' (q y) := by
      intro y
      have := ht y
      rw [bankSize] at this
      rw [v.size]
      omega
    have a := (h.extend v).row hi hu b p
    rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at a
    apply a.eq
    intro y
    have := hu y
    rw [v.size] at this
    simp only [Function.comp_apply,bankEq,scanNext _ _ this]
    rfl

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
