import FastPrepLiftLayout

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

theorem lowerBound (w p : Bool) : Tapes.Bound (lower w p) :=
  ⟨Measured.via measureBank _,(parts (parts (digits w p)).2).2,⟨bankLimit,lowerSize w p⟩⟩

theorem midBound (w p : Bool) : Tapes.Bound (medium w p) :=
  ⟨Measured.via measureBank _,(parts (parts (digits w p)).2).1,⟨bankLimit,midSize w p⟩⟩

theorem highBound (w p : Bool) : Tapes.Bound (uppermost w p) :=
  ⟨Measured.via measureBank _,(parts (digits w p)).1,⟨bankLimit,highSize w p⟩⟩

theorem previousBound (w p : Bool) : Tapes.Bound (previous w p) :=
  (lowerBound w p).both (midBound w p)

theorem Input.lowerReady (h : Input W w') (p : Bool) : Makes W (lower w' p) :=
  h.low p

theorem Input.midReady (h : Input W w') (t : Present W (lower w' p')) :
    Makes W (medium w' p') :=
  h.mid (p' := p') t

theorem Input.previousReady (h : Input W w') (p : Bool) : Makes W (previous w' p) :=
  (h.lowerReady p).join (lowerBound w' p).measured
    (fun v t ↦ (h.extend v).midReady t)

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
