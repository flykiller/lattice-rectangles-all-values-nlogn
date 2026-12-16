import FastPrepOrderCompact

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 122000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Pages
open Line.Build Cells.Setup.Frame
variable {δ : Type} {e : Codec γ} {y₀ : γ} {a' b' i' j' : α → ℕ}
variable {z : α → Build.Shape} {k' : α → Key} {u' : α → VecZ}
variable {b K L H M' : ℕ}

variable {s : Build.Shape} {u : VecZ} {flip slope : Bool}
open Sorting

namespace Aux

theorem block (h : admitted N s) (u : VecZ) (slope flip : Bool) :
    Enclosed (budget N) (seq.pack ((job s u).table slope flip)) := by
  let J := job s u
  have ht : ∀ i ∈ J.table slope flip, Enclosed (J.len slope) (Codec.unsigned.pack i) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp hi
    have hu := hj.trans_eq (Job.tableSize ..)
    apply Enclosed.single _ (J.positive _)
    rw [Int.natAbs_natCast,← Frame.getAt hj 0]
    exact (Job.entryLt hu flip).le
  apply (compact ht).up
  rw [Job.tableSize]
  apply le_trans _ (withinBudget h u slope)
  apply (sizeLeTime ..).trans
  apply Nat.succ_le_succ (Nat.mul_le_mul_right _ _)
  unfold J
  omega

theorem entry (h : admitted N s) : Enclosed (charge N) (page.pack (data s)) := by
  have ht : Enclosed (orderTime (2^s.1) (2^s.2) (budget N)) (rows.pack (data s).2) :=
    compactOrders (e := seq) (f := fun u p ↦ (job s u).table false p) #[]
      (fun u _ p ↦ block h u false p)
  exact (block h 0 true false).joined (ht.up (orderTimeLe h))

theorem blankSize (N : ℕ) : Enclosed (charge N) (page.pack blank) := by
  have ht : Enclosed 1 [0] := Enclosed.single (by decide) le_rfl
  have hp : 1 ≤ budget N := Nat.succ_pos _
  have hh : 1 ≤ limit N := Nat.mul_pos (by decide) (pow_pos (by
    exact Nat.one_le_pow _ _ (by decide : 0 < 2)) _)
  have hc : 1 ≤ orderBudget N (budget N) := Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.succ_pos _)) hh
  exact (ht.up hp).joined (ht.up hc)

theorem packed (N : ℕ) : Enclosed (total N) (layout.pack (all N)) := by
  apply compactStore (f := data) _ (blankSize N)
  intro z hz
  have h := (Finset.mem_filter.mp hz).2
  rw [gridCard] at h
  exact entry h

end Aux
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
