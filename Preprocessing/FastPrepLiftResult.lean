import FastPrepCopyWriter

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 186000
attribute [local irreducible] Transfer.line RadialNode.nodes Direct.bits Level.stage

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

variable {l₀ : ℕ}

open Tapes

theorem resultBound (w p : Bool) : Tapes.Bound (result w p) :=
  (highBound w p).both ((midBound w p).both (lowerBound w p))

theorem bankNonempty (T : Level.BankZ) : 0 < (Codec.bank.pack T).length :=
  Nat.succ_pos _

theorem Input.resultReady (h : Input W w') (a : Present W (previous w' p')) :
    Makes W (result w' p') := by
  obtain ⟨hl,hm⟩ := Present.split (d := lower w' p') (e := medium w' p') a
  have hh : Makes W (uppermost w' p') := h.high (p' := p') hm
  have cm := hm.copy (midBound w' p') (fun _ ↦ bankNonempty _)
  have cl := hl.copy (lowerBound w' p') (fun _ ↦ bankNonempty _)
  exact hh.both (highBound w' p').measured (cm.both (midBound w' p').measured cl)

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
