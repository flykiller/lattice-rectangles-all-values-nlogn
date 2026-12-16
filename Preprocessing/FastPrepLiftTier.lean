import FastPrepLiftBank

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

def later (N i : ℕ) := if i = 4 then 0 else Level.width N (i+1)

def before (N i : ℕ) := Level.width N (max 2 (i-1))

theorem monotone (N : ℕ) (h : i ≤ j) : Level.width N i ≤ Level.width N j := by
  unfold Level.width
  exact Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ h))

theorem prior (N : ℕ) (hi : 2 ≤ i) : 0 < before N i ∧ before N i ≤ Level.width N i :=
  ⟨by unfold before Level.width; positivity,monotone N (max_le hi (Nat.sub_le _ _))⟩

theorem totalSlots (hn : 2^32 ≤ N) (hi : 2 ≤ i) :
    localSlots N (Level.width N i) ≤ 393216*N :=
  (localSlotsBound hn (monotone N hi)).trans (Nat.mul_le_mul_right _ (by decide))

theorem sizes (h : Cubes.Grid W) (hl : ∀ x, 2^32 ≤ W.N x) (hi : 2 ≤ i) :
    Sizes W (fun x ↦ Level.width (W.N x) i) (fun x ↦ later (W.N x) i)
      (fun x ↦ before (W.N x) i) := by
  refine ⟨h,hl,Scale.width h.root i,?_,Scale.width h.root _,fun _ ↦ prior _ hi⟩
  unfold later
  by_cases a : i = 4
  · simp only [ite_eq_left a]
    exact Num.const 0
  · simp only [ite_eq_right a]
    exact Scale.width h.root _

noncomputable def catalog (i N : ℕ) :=
  books N (Level.width N i) (later N i) (before N i)

theorem catalogBound (hl : 2 ≤ i) (hu : i ≤ 4) : BSize.Family shelf (catalog i) :=
  bounded (BSize.levelWidth i (by omega)) (fun N _ ↦ prior N hl)

theorem catalogSize (hn : 2^32 ≤ N) (hi : 2 ≤ i) :
    (shelf.pack (catalog i N)).length ≤ (3*(51*393216+3)+2)*N :=
  space hn (totalSlots hn hi) _ _

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
