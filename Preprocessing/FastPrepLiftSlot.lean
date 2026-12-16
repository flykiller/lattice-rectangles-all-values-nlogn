import FastPrepLiftDot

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

structure Slot (W : World α) (d D u i j : α → ℕ) (w : Bool) : Prop
    extends Sizes W d D u, Node.Inputs W w where
  shelf : Available W d D u
  row : Num W.env i
  col : Num W.env j
  rowsBound : ∀ x, i x < (W.N x).sqrt / d x
  colsBound : ∀ x, j x < Level.slots (W.N x) (d x)

def tag (N d j : ℕ) := rep N (localSize N d) j

theorem Slot.sample (h : Slot W d' e' u' i' j' w') :
    Node.Source W (fun x ↦ tag (W.N x) (d' x) (j' x))
      (fun x ↦ localSize (W.N x) (d' x)) w' :=
  ⟨h.toGrid,h.toInputs,h.large,Charts.sample h.toGrid h.down h.col,Charts.localNum h.toGrid h.down,
    fun x ↦ (Charts.scaleBounds (h.large x) (h.rowsBound x)).1⟩

theorem Slot.focus (h : Slot W d' e' u' i' j' w') (side : Side) (p : Bool) :
    Node.Known W (fun x ↦ tag (W.N x) (d' x) (j' x))
      (fun x ↦ localSize (W.N x) (d' x)) w' p
      (fun x ↦ .focused (localSize (W.N x) (step side (d' x) (u' x)))
        (start side (d' x) (e' x) (i' x)) (stop side (d' x) (i' x))) :=
  h.sample.focus (Charts.localNum h.toGrid (stepNum side h.down h.prior))
    (h.shelf.read side h.row h.col h.rowsBound h.colsBound) p

theorem Slot.whole (h : Slot W d' e' u' i' j' w') (p : Bool) (k : ℕ) :
    Node.Known W (fun x ↦ tag (W.N x) (d' x) (j' x))
      (fun x ↦ localSize (W.N x) (d' x)) w' p
      (fun x ↦ .whole (i' x*d' x+k*Short.width (W.N x))
        (i' x*d' x+(k+1)*Short.width (W.N x))) := by
  have t := (Scale.sizes h.input h.root (Num.const 0)).grid.width
  have a := h.row.mul h.down
  exact h.sample.whole (a.add ((Num.const k).mul t)) (a.add ((Num.const (k+1)).mul t)) p

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
