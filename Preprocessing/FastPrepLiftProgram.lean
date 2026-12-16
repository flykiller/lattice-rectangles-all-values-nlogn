import FastPrepLiftResult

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

/-- The first copy of the lower levels supplies the next level. The second copy
places the layers in the order used by the query. -/
noncomputable def complete (w p : Bool) := (previous w p).both (result w p)

theorem completeBound (w p : Bool) : Tapes.Bound (complete w p) :=
  (previousBound w p).both (resultBound w p)

theorem Input.completeReady (h : Input W w') (p : Bool) : Makes W (complete w' p) :=
  (h.previousReady p).join (previousBound w' p).measured
    (fun v t ↦ (h.extend v).resultReady t)

theorem layersPresent (h : Present W (complete w' p')) :
    Packed W Codec.layers (fun x ↦ (queryTree w' p' (W.N x)).layers) :=
  (Present.split (d := previous w' p') (e := result w' p') h).2.via

theorem program (h : Input (X.before n) w') (p : Bool)
    (l : X.Located n (fun x ↦ ((complete w' p).pack (X.N x)).length)) :
    X.Supplies n (complete w' p) X.N (fun x ↦ X.N x*precision (X.N x)) ∧
     ∃ K : ℕ, ∀ x, X.Sound x → ((complete w' p).pack (X.N x)).length ≤ K*X.N x := by
  obtain ⟨k,g⟩ := (completeBound w' p).memory
  exact ⟨Emits.supply (h.completeReady p) (f' := id) l (completeBound w' p).digits,
    k,fun _ hx ↦ g _ hx.large⟩

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
