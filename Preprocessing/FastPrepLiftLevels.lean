import FastPrepLiftSupply

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 158000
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

noncomputable def layers (w p : Bool) (N : ℕ) :=
  Level.build Transfer.line (Direct.bits N) (coeffBits N+2) N w p (RadialNode.nodes N)

theorem layersEq (w p : Bool) (N : ℕ) : (queryTree w p N).layers = layers w p N := rfl

theorem depth (w p : Bool) (N : ℕ) :
    Level.Bounded 1 (layers w p N).low ∧ Level.Bounded 2 (layers w p N).mid ∧
      Level.Bounded 3 (layers w p N).high := Level.depth _ _ _ _ _ _ _

theorem Input.low (h : Input W w') (p : Bool) :
    Emits W (fun x ↦ Codec.bank.pack (layers w' p (W.N x)).low)
      (fun x ↦ W.N x*precision (W.N x)) :=
  h.write (i := 2) le_rfl (by decide) (initialParent W) p

theorem Input.mid (h : Input W w')
    (a : Packed W Codec.bank (fun x ↦ (layers w' p' (W.N x)).low)) :
    Emits W (fun x ↦ Codec.bank.pack (layers w' p' (W.N x)).mid)
      (fun x ↦ W.N x*precision (W.N x)) := by
  let T := fun x ↦ (layers w' p' (W.N x)).low
  have t := parent (middle h.toGrid h.large T) (fun x ↦ (depth w' p' (W.N x)).1) a
  exact h.write (i := 3) (by decide) (by decide) t p'

theorem Input.high (h : Input W w')
    (a : Packed W Codec.bank (fun x ↦ (layers w' p' (W.N x)).mid)) :
    Emits W (fun x ↦ Codec.bank.pack (layers w' p' (W.N x)).high)
      (fun x ↦ W.N x*precision (W.N x)) := by
  let T := fun x ↦ (layers w' p' (W.N x)).mid
  have t := parent (top h.toGrid h.large T) (fun x ↦ (depth w' p' (W.N x)).2.1) a
  exact h.write (i := 4) (by decide) le_rfl t p'

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
