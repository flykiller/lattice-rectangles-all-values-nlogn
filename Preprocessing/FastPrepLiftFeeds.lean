import FastPrepLiftChoice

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

def intake (N d a r u : ℕ) (C : ChildZ) (f : Line.Job → VecZ) :=
  if C.isSome then f (.focused (localSize N u) a r)
  else (List.ofFn fun i : Fin (reads N d C) ↦
    f (.whole (a+i.val*Short.width N) (a+(i.val+1)*Short.width N))).sum

theorem intakeEq {C : ChildZ} (h : C.isSome → ∃ t, C = some (u₀,t))
    (N d a r : ℕ) (f : Line.Job → VecZ) :
    intake N d a r u₀ C f =
      (List.ofFn fun i : Fin (Transfer.count N d C) ↦ f (Transfer.source N a r C i.val)).sum := by
  cases C with
  | none => rfl
  | some t =>
    obtain ⟨v,hv⟩ := h rfl
    cases hv
    simp [intake,Transfer.count,Transfer.source,List.ofFn_succ]

theorem Slot.feed (h : Slot W d' e' u' i' j' w') (z : Rules W d' u' C')
    (p : Bool) (k : Transfer.I) :
    V (env W) (fun x ↦ (List.ofFn fun b : Fin (Transfer.count (W.N x) (d' x) (C' x)) ↦
      RadialNode.nodes (W.N x) (tag (W.N x) (d' x) (j' x))
        (localSize (W.N x) (d' x)) w' p
        (Transfer.source (W.N x) (i' x*d' x) ((i' x+1)*d' x) (C' x) b.val) k).sum) := by
  let f := fun x j ↦ RadialNode.nodes (W.N x) (tag (W.N x) (d' x) (j' x))
    (localSize (W.N x) (d' x)) w' p j k
  let y := fun x (j : ℕ) ↦ f x (.whole (i' x*d' x+j*Short.width (W.N x))
    (i' x*d' x+(j+1)*Short.width (W.N x)))
  have a := boundedSum (y := y) (number (z.number h.toGrid h.down)) z.cap
    (fun j ↦ h.whole p j k)
  apply (V.select (p := fun x ↦ (C' x).isSome = true) (scalar z.active)
    (h.focus .child p k) a).eq
  intro x
  exact intakeEq (z.valid x) (W.N x) (d' x) (i' x*d' x) ((i' x+1)*d' x) (f x)

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
