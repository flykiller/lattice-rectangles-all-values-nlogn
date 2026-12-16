import FastLedgerCombineDims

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
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

namespace Combine
open Factors
variable {b : α → ℕ} {a' : α → ℕ} {ps : List ℕ}

theorem slot (hi : i < (dims k).length) : i-offset k < arity k := by
  rw [length] at hi
  by_cases h : split2 k
  · have hh : 0 < arity k := by
      rw [arity,Factors.bases (doubled h),List.length_cons];omega
    omega
  rw [offset,ite_eq_right h] at *
  omega

def adjust (k i z : ℕ) :=
  if split2 k then if i=0 then 2 else if i=1 then primary k/4 else z else z

theorem dimensionAt (hi : i < (dims k).length) :
    (dims k)[i] = adjust k i (radixAt k ((CRT.bases k)[i-offset k]'(slot hi))) := by
  by_cases h : split2 k
  · simp only [two h,adjust,ite_eq_left h,offset,Factors.bases (doubled h)] at *
    match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 =>
      simp only [Nat.succ_ne_zero,Nat.succ_sub_one,List.getElem_cons_succ,
        List.getElem_map]
      rfl
  simp only [single h,adjust,ite_eq_right h,offset,Nat.sub_zero,List.getElem_map] at *

theorem splitNum (h : Info W b) (hp : Num W.env p) (hl : ∀ x, p x < b x) :
    Z W.env (fun x ↦ if split2 (p x) then 1 else 0) := by
  have he := (h.leastAt hp hl).val.equal (Z.const 2)
  have hg := Codec.testLt (Num.const 7) (h.power hp hl)
  refine (he.mul hg).eq ?_
  intro x
  unfold split2
  split_ifs <;> omega

theorem numAxes (h : Info W b) (hp : Num W.env p) (hl : ∀ x, p x < b x) :
    Num W.env (fun x ↦ (dims (p x)).length) :=
  ((h.count hp hl).add (Num.select (splitNum h hp hl) (Num.const 1) (Num.const 0))).eq
    (fun x ↦ (length (p x)).symm)

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
