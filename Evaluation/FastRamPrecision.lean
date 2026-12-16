import FastRamPieces

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N k i : ℕ} {s : Bank w}

-- Count the binary digits of N+1. The table starts after its two header cells.
def countInit : Block :=
  .one 4 ▷ .op .add 0 0 4 ▷ .op .add 7 0 4 ▷ .op .sub 6 6 6

def countBody : Block := .op .shr 0 0 4 ▷ .op .add 6 6 4
def cutBits : Block := .op .shr 6 6 4 ▷ .op .shr 6 6 4
def findBits : Block := countInit ▷ .loop 0 countBody ▷ cutBits

def countStart (s : Bank w) :=
  gate (gate (gate (set s 4 (wrap w 1)) .add 0 0 4) .add 7 0 4) .sub 6 6 6
def countNext (s : Bank w) := gate (gate s .shr 0 0 4) .add 6 6 4
def cutState (s : Bank w) := gate (gate s .shr 6 6 4) .shr 6 6 4

structure CountState (N i : ℕ) (s : Bank w) : Prop where
  value : (s 0).val = (N+1)/2^i
  unit : s 4 = 1
  counter : s 6 = (i:Word w)
  base : (s 7).val = N+2

theorem countInitSpec (h : (s 0).val = N) (hn : N+2 < 2^w) (z : Word w) :
    Does z countInit s (countStart s) 4 ∧ CountState N 0 (countStart s) := by
  have he : s 0 = (N:Word w) := by rw [← h,castVal]
  have hh : alu .add (s 0) (wrap w 1) = ((N+1:ℕ):Word w) := by
    rw [addEq,he,wrapEq,Nat.cast_add]
  refine ⟨.seq (.one ..) (.seq (.op ..) (.seq (.op ..) (.op ..))),?_,?_,?_,?_⟩
  · change (alu .add (s 0) (wrap w 1)).val = _
    rw [hh,valNat (by omega : N+1 < 2^w),pow_zero,Nat.div_one]
  · change wrap w 1 = _
    rw [wrapEq,Nat.cast_one]
  · change alu .sub (s 6) (s 6) = _
    rw [subEq,sub_self,Nat.cast_zero]
  · change (alu .add (alu .add (s 0) (wrap w 1)) (wrap w 1)).val = _
    rw [hh,addEq,wrapEq,← Nat.cast_add]
    exact valNat hn

theorem CountState.next (hs : CountState N i s) (hw : 0 < w) :
    CountState N (i+1) (gate (countNext s) .sub 3 3 3) := by
  refine ⟨?_,hs.unit,?_,hs.base⟩
  · change (alu .shr (s 0) (s 4)).val = _
    rw [hs.unit,half hw,hs.value,Nat.div_div_eq_div_mul,pow_succ]
  · change alu .add (s 6) (s 4) = _
    rw [addEq,hs.counter,hs.unit,Nat.cast_add,Nat.cast_one]

theorem countLoopSpec (hs : CountState N i s) (hw : 0 < w) (hk : i+k = precision N)
    (z : Word w) :
    ∃ t, Does z (.loop 0 countBody) s t (5*k+1) ∧ CountState N (precision N) t := by
  induction k generalizing i s with
  | zero =>
    rw [Nat.add_zero] at hk
    subst i
    have hu : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
    exact ⟨s,.stop (hs.value.trans (Nat.div_eq_of_lt (by omega))),hs⟩
  | succ k ih =>
    have hu : 2^i < N+2 := lt_of_not_ge (fun h ↦
      (show ¬precision N ≤ i by omega) ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h))
    have hv : (s 0).val ≠ 0 := by
      rw [hs.value]
      exact (Nat.div_pos (by omega) (by positivity)).ne'
    obtain ⟨t,he,ht⟩ := ih (hs.next hw) (by omega)
    rw [show 5*(k+1)+1 = 2+3+(5*k+1) by omega]
    have hb : Does z countBody s (countNext s) 2 := .seq (.op ..) (.op ..)
    exact ⟨t,.more hv hb he,ht⟩

theorem findBitsSpec (h : (s 0).val = N) (hn : N+2 < 2^w) (hp : precision N ≤ w)
    (z : Word w) : ∃ t, Does z findBits s t (5*precision N+7) ∧
      (t 6).val = digitBits N ∧ (t 7).val = N+2 := by
  have hw : 0 < w := Nat.pos_of_ne_zero (by intro h0; rw [h0,pow_zero] at hn; omega)
  obtain ⟨hd,hs⟩ := countInitSpec h hn z
  obtain ⟨u,he,hu⟩ := countLoopSpec hs hw (Nat.zero_add _) z
  have hc : Does z cutBits u (cutState u) 2 := .seq (.op ..) (.op ..)
  rw [show 5*precision N+7 = 4+(5*precision N+1+2) by omega]
  refine ⟨cutState u,.seq hd (.seq he hc),?_,hu.base⟩
  change (alu .shr (alu .shr (u 6) (u 4)) (u 4)).val = _
  rw [hu.unit,half hw,half hw,hu.counter,valNat (hp.trans_lt Nat.lt_two_pow_self),
    Nat.div_div_eq_div_mul]
  rfl

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
