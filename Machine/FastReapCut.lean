import FastReapUpdate

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Reap
open Ledger Ledger.Strand Safe
open Finset Rectangles.Sieve Rectangles.FastSieve Brush
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Pass
variable {ord : Bool} {r : ℕ} {u : ℕ × ℕ} {f : Rectangles.Sieve.Table}

theorem unchanged {l : List (ℕ × ℕ)} (h : ∀ u ∈ l, j ≠ u.1*u.2) :
    applyList ord l f j = f j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (if j=a.1*a.2 then _ else applyList ord l f j) = _
    rw [ite_eq_right (h a (by simp))]
    exact ih (fun u hu ↦ h u (List.mem_cons_of_mem _ hu))

theorem append (ord : Bool) (x y : List (ℕ × ℕ)) (f : Rectangles.Sieve.Table) :
    applyList ord (x ++ y) f = applyList ord x (applyList ord y f) :=
  List.foldr_append

theorem extreme (hp : 0 < k) (ord : Bool) (r m j : ℕ) (f : Rectangles.Sieve.Table) :
    applyList ord ((Order.row k m).drop r) f j = f j ∨
    applyList ord ((Order.row k m).drop r) f j = applyList ord (Order.row k m) f j := by
  by_cases hj : j ≤ k*r
  · left
    apply unchanged
    intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hu
    simp only [List.getElem_drop,Order.row,List.getElem_map,List.getElem_range]
    exact (lt_of_le_of_lt hj (Nat.mul_lt_mul_of_pos_left (by omega) hp)).ne
  · right
    have hh : applyList ord ((Order.row k m).take r)
        (applyList ord ((Order.row k m).drop r) f) j = applyList ord ((Order.row k m).drop r) f j := by
      apply unchanged
      intro u hu
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hu
      simp only [List.getElem_take,Order.row,List.getElem_map,List.getElem_range]
      rw [List.length_take] at hi
      exact Ne.symm (lt_of_le_of_lt (Nat.mul_le_mul_left k (by omega)) (lt_of_not_ge hj)).ne
    rw [← append,List.take_append_drop] at hh
    exact hh.symm

end Pass
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
