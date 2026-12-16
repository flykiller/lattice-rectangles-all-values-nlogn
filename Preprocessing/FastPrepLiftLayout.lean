import FastPrepTapeParts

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

noncomputable def lower (w p : Bool) :=
  Codec.bank.via (fun N ↦ (layers w p N).low)

noncomputable def medium (w p : Bool) :=
  Codec.bank.via (fun N ↦ (layers w p N).mid)

noncomputable def uppermost (w p : Bool) :=
  Codec.bank.via (fun N ↦ (layers w p N).high)

noncomputable def previous (w p : Bool) := (lower w p).both (medium w p)

noncomputable def result (w p : Bool) := Codec.layers.via (layers w p)

theorem digits (w p : Bool) : BSize.Record
    ((uppermost w p).both ((medium w p).both (lower w p))) :=
  BSize.layers w p

theorem lowerSize (w p : Bool) (N : ℕ) (hn : 2^32 ≤ N) :
    ((lower w p).pack N).length ≤ bankLimit*N :=
  bankSpace (d := Level.width N 2) (D := Level.width N 3) (C := none) (w₀ := w) (p₀ := p)
    hn (monotone _ (by decide)) (totalSlots hn le_rfl) (depth w p N).1 (by decide)

theorem midSize (w p : Bool) (N : ℕ) (hn : 2^32 ≤ N) :
    ((medium w p).pack N).length ≤ bankLimit*N :=
  bankSpace (d := Level.width N 3) (D := Level.width N 4)
    (C := Level.choose N (Level.width N 2) (Level.width N 3) (layers w p N).low)
    (w₀ := w) (p₀ := p) hn (monotone _ (by decide)) (totalSlots hn (by decide))
    (depth w p N).2.1 (by decide)

theorem highSize (w p : Bool) (N : ℕ) (hn : 2^32 ≤ N) :
    ((uppermost w p).pack N).length ≤ bankLimit*N :=
  bankSpace (d := Level.width N 4) (D := 0)
    (C := Level.choose N (Level.width N 3) (Level.width N 4) (layers w p N).mid)
    (w₀ := w) (p₀ := p) hn le_rfl (totalSlots hn (by decide)) (depth w p N).2.2 (by decide)

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
