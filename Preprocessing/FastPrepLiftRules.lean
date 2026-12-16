import FastPrepLiftSlot
import BlockFallback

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

structure Rules (W : World α) (d u : α → ℕ) (C : α → ChildZ) : Prop where
  active : Calc.Flag W.env (fun x ↦ (C x).isSome)
  valid : ∀ x, (C x).isSome → ∃ t, C x = some (u x,t)
  count : ∀ x, C x = none → d x / Short.width (W.N x) ≤ 327680

theorem Rules.extend (h : Rules W d' u' C') (v : Extends U W q) :
    Rules U (d' ∘ q) (u' ∘ q) (C' ∘ q) := by
  refine ⟨v.scalar h.active,fun y ↦ h.valid (q y),?_⟩
  intro y hy
  rw [v.size]
  exact h.count _ hy

def reads (N d : ℕ) (C : ChildZ) :=
  if C.isSome then 0 else d / Short.width N

theorem Rules.cap (h : Rules W d' u' C') (x : α) :
    reads (W.N x) (d' x) (C' x) ≤ 327680 := by
  unfold reads
  cases e : C' x with
  | none => exact h.count x e
  | some t => exact Nat.zero_le _

theorem Rules.number (h : Rules W d' u' C') (g : Cubes.Grid W) (hd : Num W.env d') :
    Num W.env (fun x ↦ reads (W.N x) (d' x) (C' x)) :=
  Num.select (p := fun x ↦ (C' x).isSome = true) h.active (Num.const 0)
    (hd.div (Scale.sizes g.input g.root (Num.const 0)).grid.width)

theorem lowCount (N : ℕ) : Level.width N 2 / Short.width N ≤ 327680 := by
  change Short.width N / Short.width N ≤ 327680
  exact (Nat.div_self (by unfold Short.width; positivity : 0 < Short.width N)).le.trans (by decide)

theorem countBound (h : localSize N d ≤ 327680*Short.width N) :
    d / Short.width N ≤ 327680 :=
  Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self d (Short.width N)).trans
    ((le_max_right _ _).trans h)) (by unfold Short.width; positivity)

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
