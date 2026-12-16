import FastScriptFragment
import FastCellLevel

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c N m : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Extra
open Line
variable {x : ℕ}

theorem logStep (x : ℕ) : extra x = Nat.log 2 (4*x+3)+1 := by
  have hp := Nat.pow_log_le_self 2 (show 4*x+3 ≠ 0 by omega)
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4*x+3)
  unfold extra
  exact le_antisymm ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega))
    ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega))

def start : List Assignment :=
  [.binary 9 9 10 (.op .add),.binary 10 10 10 (.op .add),
   .literal 11 3,.binary 10 11 10 (.op .add)]

def finish : List Assignment :=
  [.literal 11 1,.binary 12 11 14 (.op .add),.binary 13 13 15 (.op .add)]

def run := (script start).seq ((levelBlock 10 12).seq (script finish))

theorem startEq (h : (M 9).val = x) (hb : extra x < w) :
    (Assignment.execute M start 10).val = 4*x+3 := by
  have hx : M 9 = (x:Word w) := by rw [← h,castVal]
  have hr := Nat.le_pow_clog (by decide : 1 < 2) (4*x+4)
  have ht := Nat.pow_lt_pow_right (by decide : 1 < 2) hb
  unfold extra at ht
  change (alu .add (alu .add (alu .add (M 9) (M 9)) (alu .add (M 9) (M 9)))
    ((3:ℕ):Word w)).val = _
  rw [hx,addEq,addEq,addEq,← Nat.cast_add,← Nat.cast_add,← Nat.cast_add,
    show x+x+(x+x)+3 = 4*x+3 by omega,valNat (by omega)]

theorem finishEq (h : (M 12).val = Nat.log 2 (4*x+3))
    (p : (M 13).val = 2^Nat.log 2 (4*x+3)) (hb : extra x < w) :
    (Assignment.execute M finish 14).val = extra x ∧
    (Assignment.execute M finish 15).val = 2^extra x := by
  have h₁ : M 12 = ((Nat.log 2 (4*x+3):ℕ):Word w) := by rw [← h,castVal]
  have h₂ : M 13 = ((2^Nat.log 2 (4*x+3):ℕ):Word w) := by rw [← p,castVal]
  have ht := Nat.pow_lt_pow_right (by decide : 1 < 2) hb
  constructor
  · change (alu .add (M 12) ((1:ℕ):Word w)).val = _
    rw [h₁,addEq,← Nat.cast_add,← logStep,valNat (hb.trans Nat.lt_two_pow_self)]
  · change (alu .add (M 13) (M 13)).val = _
    rw [h₂,addEq,← Nat.cast_add,← Nat.mul_two,← pow_succ,← logStep,valNat ht]

theorem works (g : Size N w a c) (h : Ready m N s M)
    (hi : (M 9).val = x) (hb : extra x < w) :
    run.Works a c m N s M (fun T ↦ (T 14).val = extra x ∧
      (T 15).val = 2^extra x ∧ ∀ j ≥ 16, T j = M j) := by
  have hn := g.large
  have hp := startEq hi hb
  apply (scriptWorks g h (us := start) (le_trans (by decide : Assignment.slots start ≤ 2^32) hn)).seq
  rintro t T ht rfl
  apply (levelRun (i := 10) (j := 12) g ht (by omega) (by omega) (by rw [hp]; omega)).seq
  rintro v U hu ⟨hl,he,hk⟩
  rw [hp] at hl he
  apply (scriptWorks g hu (us := finish) (le_trans (by decide : Assignment.slots finish ≤ 2^32) hn)).weaken
  rintro Z rfl
  obtain ⟨h₁,h₂⟩ := finishEq hl he hb
  refine ⟨h₁,h₂,fun j hj ↦ ?_⟩
  rw [Assignment.preserved (by exact hj),hk _ (by omega) (by omega),
    Assignment.preserved (le_trans (by decide : Assignment.slots start ≤ 16) hj)]

end Cells.Extra

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
