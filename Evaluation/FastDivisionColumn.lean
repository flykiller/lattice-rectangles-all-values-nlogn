import FastDivisionTrial

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w b base n i : ℕ} {s : Bank w}

def seedInit : Block :=
  .one 5 ▷ .op .shl 5 5 6 ▷ .op .shl 5 5 6 ▷ .op .sub 2 2 2 ▷ testRemainder

def seedStart (s : Bank w) :=
  gate (gate (gate (set s 5 (wrap w 1)) .shl 5 5 6) .shl 5 5 6) .sub 2 2 2

def seedColumn : Block := seedInit ▷ .loop 7 trialStep

theorem seedInitSpec (hs : ScanState b base n i s) (hb : b < w)
    (hu : radix b ^ 2 < 2^w) (z : Word w) :
    Does z seedInit s (tested (seedStart s)) 7 ∧
      TrialState b base n i 0 (radix b ^ 2) (tested (seedStart s)) := by
  obtain ⟨ht,he⟩ := testRemainderSpec (seedStart s) z (by omega)
  have hi : (seedStart s 1).val = i := hs.index
  have hh : (seedStart s 5).val = radix b ^ 2 := by
    change (alu .shl (alu .shl (wrap w 1) (s 6)) (s 6)).val = _
    rw [shiftLeft _ _ (hs.shift.trans_lt hb),shiftLeft _ _ (hs.shift.trans_lt hb),
      hs.shift,wrapEq,Nat.cast_one,one_mul,← Nat.cast_mul,← pow_two,valNat hu]
  rw [hi,hh] at he
  refine ⟨.seq (.one ..) (.seq (.op ..) (.seq (.op ..) (.seq (.op ..) ht))),
    ⟨hs.left,hs.index,hs.cursor,hs.shift⟩,?_,hh,he⟩
  change alu .sub (s 2) (s 2) = _
  rw [subEq,sub_self,Nat.cast_zero]

def seedValue (b i : ℕ) := radix b^2 / i

theorem seedTime (hi : radix b ≤ i) : seedValue b i ≤ radix b := by
  have hp : 0 < radix b := by unfold radix; positivity
  have hl := Nat.div_mul_le_self (radix b^2) i
  have h := (Nat.mul_le_mul_left (seedValue b i) hi).trans hl
  rw [pow_two] at h
  exact Nat.le_of_mul_le_mul_right h hp

theorem quotientColumn (hb : b < w) (hu : radix b ^ 2 < 2^w) :
    Column w b (radix b) (2*radix b) (9*radix b+8) seedColumn (seedValue b) := by
  intro base i s z hi _ hs
  have hd : 0 < i := lt_of_lt_of_le (by unfold radix; positivity) hi
  have hl : seedValue b i*i ≤ radix b ^ 2 := Nat.div_mul_le_self _ _
  have hx : radix b ^ 2 < (seedValue b i + 1)*i :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  obtain ⟨hc,hu⟩ := seedInitSpec hs hb hu z
  obtain ⟨t,hr,ht,he⟩ := trialLoopSpec hu (by omega) hl hx z
  rw [Nat.zero_add] at he
  have := seedTime hi
  exact ⟨t,_,.seq hc hr,by omega,ht,he⟩

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
