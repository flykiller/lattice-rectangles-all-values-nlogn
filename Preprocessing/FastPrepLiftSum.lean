import FastPrepNodeUse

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

theorem difference (a : V E v') (b : V E z') :
    V E (fun x ↦ v' x - z' x) := ⟨a.re.sub b.re,a.im.sub b.im⟩

theorem sumEq (f : ℕ → VecZ) (h : i ≤ k) :
    (List.ofFn fun j : Fin k ↦ if j.val < i then f j.val else 0).sum =
      (List.ofFn fun j : Fin i ↦ f j.val).sum := by
  rw [Fin.sum_ofFn,Fin.sum_ofFn]
  rw [← Finset.sum_range (fun j ↦ if j < i then f j else 0),← Finset.sum_range f]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono h) ?_ ?_
  · intro j hj
    have := (Finset.mem_sdiff.mp hj).2
    exact ite_eq_right (mt Finset.mem_range.mpr this)
  · intro j hj
    exact (ite_eq_left (Finset.mem_range.mp hj)).symm

theorem boundedSum {y : α → ℕ → VecZ} (h : Num E n) (hb : ∀ x, n x ≤ k)
    (ht : ∀ j, V E (fun x ↦ y x j)) :
    V E (fun x ↦ (List.ofFn fun j : Fin (n x) ↦ y x j.val).sum) := by
  apply V.eq (v := fun x ↦ (List.ofFn fun j : Fin (n x) ↦ y x j.val).sum)
    (u := fun x ↦ (List.ofFn fun j : Fin k ↦ if j.val < n x then y x j.val else 0).sum)
  · apply V.sum
    intro j
    have t := ((Z.const (j.val:ℤ)).lt h.val).eq
      (g := fun x ↦ if j.val < n x then 1 else 0) (by intro; simp)
    exact V.select t (ht j.val) (V.const 0)
  · exact fun x ↦ sumEq (y x) (hb x)

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
