import FastPrepLiftCabinet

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


namespace Lift
open Cells.Setup.Frame Transfer
variable {d D u₀ b l z : ℕ} {u' d' e' i' j' s' m' l' r' : α → ℕ}

variable {ι : Type} {E : α → ι → ℤ}
variable {v' z' : α → VecZ} {A : α → NodesZ} {b' : α → ℕ}

variable {w' p' : Bool} {C' : α → ChildZ} {T' : α → Level.BankZ}

variable {l₀ : ℕ}

structure Input (W : World α) (w : Bool) : Prop extends Cubes.Grid W, Node.Inputs W w where
  large : ∀ x, 2^32 ≤ W.N x
  plans : Packed W cabinet (fun x ↦ guides (W.N x))

theorem Input.extend (h : Input W w') (v : Extends U W q) : Input U w' :=
  ⟨h.toGrid.extend v,h.toInputs.extend v,fun y ↦ by rw [v.size]; exact h.large _,
    (h.plans.extend v).eq (fun y ↦ by rw [v.size])⟩

theorem Input.table (h : Input W w') (hl : 2 ≤ i) (hu : i ≤ 4) :
    Available W (fun x ↦ Level.width (W.N x) i) (fun x ↦ later (W.N x) i)
      (fun x ↦ before (W.N x) i) := by
  have t := h.plans
  unfold cabinet at t
  interval_cases i
  · exact t.split.1
  · exact t.split.2.split.1
  · exact t.split.2.split.2

theorem Input.write (h : Input W w') (hl : 2 ≤ i) (hu : i ≤ 4)
    (a : Parent W (fun x ↦ Level.width (W.N x) i) (fun x ↦ before (W.N x) i) C' k)
    (p : Bool) :
    Emits W (fun x ↦ Codec.bank.pack (bank (W.N x) (Level.width (W.N x) i)
      (later (W.N x) i) w' p (C' x))) (fun x ↦ W.N x*precision (W.N x)) := by
  have t : Stage W (fun x ↦ Level.width (W.N x) i) (fun x ↦ later (W.N x) i)
      (fun x ↦ before (W.N x) i) w' C' k :=
    ⟨sizes h.toGrid h.large hl,h.toInputs,a,h.table hl hu⟩
  exact t.emit p (fun _ ↦ monotone _ hu) (fun x ↦ totalSlots (h.large x) hl)

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
