import FastLedgerSheetsArchive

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
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace FactorsList
open Ledger.Group
variable {I J D E R : α → ℕ} {a' b' d' e' r l : ℕ} {ord wt : Bool}

def selected (d m : ℕ) := (List.range m).filter (fun e ↦ decide (1 < e ∧ e ∣ d))
def rank (d m : ℕ) := (selected d m).length
def count (d : ℕ) := rank d (d+1)
def address (d i : ℕ) := if 1 < i ∧ i ∣ d then rank d i else d+1
def element (d j : ℕ) := (Machine.factors d).getD j 0

theorem limit (d i : ℕ) : rank d i ≤ i :=
  (List.length_filter_le _ _).trans_eq List.length_range

theorem next (d i : ℕ) : selected d (i+1) =
    if 1 < i ∧ i ∣ d then selected d i ++ [i] else selected d i := by
  by_cases h : 1 < i ∧ i ∣ d <;> simp [selected,List.range_succ,h]

theorem advanced (d i : ℕ) : rank d (i+1) = rank d i+Sheets.active d i := by
  rw [rank,next,rank,Sheets.active]
  split <;> simp

theorem upto (hi : i ≤ d'+1) (hj : j < rank d' i) :
    Patch.reverse (d'+1) (address d') i j = (selected d' i).getD j 0 := by
  induction i with
  | zero => have := limit d' 0;omega
  | succ i ih =>
    rw [advanced] at hj
    rw [Patch.reverse,next,address]
    unfold Sheets.active at hj
    split
    · rename_i h
      rw [ite_eq_left h] at hj
      by_cases he : j = rank d' i
      · subst j
        rw [Function.update_self]
        simp [rank,List.getD_eq_getElem?_getD]
      · have ht : j < rank d' i := by omega
        rw [Function.update_of_ne he,ih (by omega) ht]
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (show j < (selected d' i).length from ht)]
    · rename_i h
      rw [ite_eq_right h] at hj
      have := limit d' i
      rw [Function.update_of_ne (show j ≠ d'+1 by omega)]
      exact ih (by omega) (by omega)

theorem atIndex (h : j < count d') :
    Patch.reverse (d'+1) (address d') (d'+1) j = element d' j := upto le_rfl h

theorem included (hd : 0 < d') (hj : j < count d') : element d' j ∈ divisors d' := by
  rw [← Machine.factorsEq hd,List.mem_toFinset,element,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show j < (Machine.factors d').length from hj)]
  exact List.getElem_mem _

theorem card (hd : 0 < d') : count d' = (divisors d').card := by
  rw [← Machine.factorsEq hd,Machine.factors,List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  rfl

theorem sum {δ : Type} [AddCommMonoid δ] (f : ℕ → δ) (d : ℕ) :
    ((Machine.factors d).map f).sum = ∑ j ∈ range (count d), f (element d j) := by
  have he : Machine.factors d = List.ofFn (fun j : Fin (count d) ↦ element d j.val) := by
    apply List.ext_getElem
    · rw [List.length_ofFn];rfl
    · intro i hi _
      rw [List.getElem_ofFn,element,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
      rfl
  rw [he,List.map_ofFn,List.sum_ofFn,← Fin.sum_univ_eq_sum_range]
  rfl

end FactorsList
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
