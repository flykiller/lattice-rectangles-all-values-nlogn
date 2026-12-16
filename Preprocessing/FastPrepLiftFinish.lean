import FastPrepLiftFeeds

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 195000
attribute [local irreducible] Level.prepare Level.slots Transfer.rep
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

def values (N d D i j : ℕ) (w p : Bool) (C : ChildZ) :=
  Transfer.delta N (RadialNode.nodes N) d (tag N d j) (localSize N d)
    (i*d/D*D) (i*d) ((i+1)*d) w p C

noncomputable def coeffs (N d D i j : ℕ) (w p : Bool) (C : ChildZ) :=
  Transfer.fit Transfer.line (Direct.bits N) (coeffBits N+2) (values N d D i j w p C)

theorem Slot.valuesAt (h : Slot W d' e' u' i' j' w') (z : Rules W d' u' C')
    (p : Bool) (k : Transfer.I) : V (env W) (fun x ↦
      values (W.N x) (d' x) (e' x) (i' x) (j' x) w' p (C' x) k) :=
  difference (h.feed z p k) (difference (h.focus .right p k) (h.focus .left p k))

theorem Slot.fitted (h : Slot W d' e' u' i' j' w') (z : Rules W d' u' C')
    (p : Bool) (k : Transfer.I) : V (env W) (fun x ↦
      (coeffs (W.N x) (d' x) (e' x) (i' x) (j' x) w' p (C' x)).getD k.val 0) :=
  Lift.fitted (A := fun x ↦ values (W.N x) (d' x) (e' x) (i' x) (j' x) w' p (C' x))
    (h.valuesAt z p) h.input k

theorem middle (g : Cubes.Grid W) (hl : ∀ x, 2^32 ≤ W.N x) (T : α → Level.BankZ) :
    Rules W (fun x ↦ Level.width (W.N x) 3) (fun x ↦ Level.width (W.N x) 2)
      (fun x ↦ Level.choose (W.N x) (Level.width (W.N x) 2) (Level.width (W.N x) 3) (T x)) :=
  upper g (Scale.width g.root 2) (Scale.width g.root 3) T (fun x ↦ fallbackMid (hl x))

theorem top (g : Cubes.Grid W) (hl : ∀ x, 2^32 ≤ W.N x) (T : α → Level.BankZ) :
    Rules W (fun x ↦ Level.width (W.N x) 4) (fun x ↦ Level.width (W.N x) 3)
      (fun x ↦ Level.choose (W.N x) (Level.width (W.N x) 3) (Level.width (W.N x) 4) (T x)) :=
  upper g (Scale.width g.root 3) (Scale.width g.root 4) T (fun x ↦ fallbackTop (hl x))

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
