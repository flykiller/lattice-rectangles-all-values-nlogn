import FastDivisionLength

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w b base n i j r k : ℕ} {s : Bank w}

def testRemainder : Block :=
  .op .lt 3 5 1 ▷ .one 7 ▷ .op .sub 7 7 3
def tested (s : Bank w) :=
  gate (set (gate s .lt 3 5 1) 7 (wrap w 1)) .sub 7 7 3
def trialStep : Block :=
  .op .sub 5 5 1 ▷ .one 3 ▷ .op .add 2 2 3 ▷ testRemainder
def reduced (s : Bank w) :=
  gate (set (gate s .sub 5 5 1) 3 (wrap w 1)) .add 2 2 3

theorem testRemainderSpec (s : Bank w) (z : Word w) (hw : 0 < w) :
    Does z testRemainder s (tested s) 3 ∧
    ((tested s 7).val ≠ 0 ↔ (s 1).val ≤ (s 5).val) := by
  refine ⟨.seq (.op ..) (.seq (.one ..) (.op ..)),?_⟩
  change (alu .sub (wrap w 1) (alu .lt (s 5) (s 1))).val ≠ 0 ↔ _
  rw [subEq]
  by_cases h : (s 5).val < (s 1).val
  · have he : alu .lt (s 5) (s 1) = wrap w 1 := by rw [alu,ite_eq_left h]
    rw [he,sub_self]
    simp [not_le.mpr h]
  · have he : alu .lt (s 5) (s 1) = wrap w 0 := by rw [alu,ite_eq_right h]
    rw [he,wrapEq,wrapEq,Nat.cast_zero,sub_zero,Nat.cast_one,oneVal hw]
    simp [le_of_not_gt h]

structure TrialState (b base n i j r : ℕ) (s : Bank w) : Prop
    extends ScanState b base n i s where
  acc : s 2 = (j:Word w)
  rest : (s 5).val = r
  more : (s 7).val ≠ 0 ↔ i ≤ r

theorem subWordVal (x y : Word w) (h : y.val ≤ x.val) : (alu .sub x y).val = x.val-y.val := by
  have he := valNat ((Nat.sub_le x.val y.val).trans_lt x.isLt)
  rw [Nat.cast_sub h,castVal,castVal] at he
  rw [subEq,he]

theorem trialStepSpec (hs : TrialState b base n i j r s) (h : i ≤ r)
    (hw : 0 < w) (z : Word w) :
    Does z trialStep s (tested (reduced s)) 6 ∧
    TrialState b base n i (j+1) (r-i) (gate (tested (reduced s)) .sub 3 3 3) := by
  obtain ⟨ht,he⟩ := testRemainderSpec (reduced s) z hw
  have hd : (reduced s 5).val = r-i := by
    change (alu .sub (s 5) (s 1)).val = _
    rw [subWordVal _ _ (by rw [hs.index,hs.rest]; exact h),hs.rest,hs.index]
  have hi : (reduced s 1).val = i := hs.index
  rw [hi,hd] at he
  refine ⟨.seq (.op ..) (.seq (.one ..) (.seq (.op ..) ht)),
    ⟨hs.left,hs.index,hs.cursor,hs.shift⟩,?_,hd,he⟩
  change alu .add (s 2) (wrap w 1) = _
  rw [addEq,hs.acc,wrapEq,Nat.cast_add]

theorem trialLoopSpec (hs : TrialState b base n i j r s) (hw : 0 < w)
    (hl : k*i ≤ r) (hu : r < (k+1)*i) (z : Word w) :
    ∃ t, Does z (.loop 7 trialStep) s t (9*k+1) ∧ ScanState b base n i t ∧
      t 2 = ((j+k:ℕ):Word w) := by
  induction k generalizing s j r with
  | zero =>
    have hn : (s 7).val = 0 := by
      by_contra h
      have := hs.more.mp h
      rw [Nat.zero_add,Nat.one_mul] at hu
      omega
    exact ⟨s,.stop hn,hs.toScanState,hs.acc⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hl hu
    have hh : i ≤ r := by omega
    obtain ⟨hd,hx⟩ := trialStepSpec hs hh hw z
    obtain ⟨t,ht,hv,he⟩ := ih hx (by omega) (by omega)
    rw [show 9*(k+1)+1 = 6+3+(9*k+1) by omega,show j+(k+1) = j+1+k by omega]
    exact ⟨t,.more (hs.more.mpr hh) hd ht,hv,he⟩

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
