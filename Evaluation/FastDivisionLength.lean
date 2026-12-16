import FastDivisionScan

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w b base n i j k : ℕ} {s : Bank w}

def bitLength (i : ℕ) := Nat.clog 2 (i+1)

theorem bitsOfPos (hi : 0 < i) : bitLength i = Nat.log 2 i + 1 := by
  have hh : i+1 ≤ 2^(Nat.log 2 i + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hl := Nat.pow_log_le_self 2 hi.ne'
  refine Nat.le_antisymm (Nat.clog_le_of_le_pow hh) ?_
  by_contra! h
  have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (show bitLength i ≤ Nat.log 2 i by omega)
  omega

def digitInit : Block := .op .band 5 1 1 ▷ .op .sub 2 2 2 ▷ .one 7
def digitLoop : Block := .op .shr 5 5 7 ▷ .op .add 2 2 7
def digitStart (s : Bank w) := set (gate (gate s .band 5 1 1) .sub 2 2 2) 7 (wrap w 1)
def digitNext (s : Bank w) := gate (gate s .shr 5 5 7) .add 2 2 7

structure ShiftLoop (b base n i j : ℕ) (s : Bank w) : Prop
    extends ScanState b base n i s where
  number : (s 5).val = i / 2^j
  count : s 2 = (j:Word w)
  unit : s 7 = wrap w 1

theorem digitInitSpec (hs : ScanState b base n i s) (z : Word w) :
    Does z digitInit s (digitStart s) 3 ∧ ShiftLoop b base n i 0 (digitStart s) := by
  refine ⟨.seq (.op ..) (.seq (.op ..) (.one ..)),
    ⟨hs.left,hs.index,hs.cursor,hs.shift⟩,?_,?_,rfl⟩
  · change (alu .band (s 1) (s 1)).val = _
    rw [selfAnd,hs.index,pow_zero,Nat.div_one]
  · change alu .sub (s 2) (s 2) = _
    rw [subEq,sub_self,Nat.cast_zero]

theorem ShiftLoop.next (hs : ShiftLoop b base n i j s) (hw : 0 < w) :
    ShiftLoop b base n i (j+1) (gate (digitNext s) .sub 3 3 3) := by
  refine ⟨⟨hs.left,hs.index,hs.cursor,hs.shift⟩,?_,?_,hs.unit⟩
  · change (alu .shr (s 5) (s 7)).val = _
    rw [hs.unit,wrapEq,Nat.cast_one,half hw,hs.number,Nat.div_div_eq_div_mul,pow_succ]
  · change alu .add (s 2) (s 7) = _
    rw [addEq,hs.count,hs.unit,wrapEq,Nat.cast_add]

theorem digitLoopSpec (hs : ShiftLoop b base n i j s) (hw : 0 < w)
    (hk : j+k = bitLength i) (z : Word w) :
    ∃ t, Does z (.loop 5 digitLoop) s t (5*k+1) ∧ ShiftLoop b base n i (bitLength i) t := by
  induction k generalizing j s with
  | zero =>
    rw [Nat.add_zero] at hk
    subst j
    have hu : i+1 ≤ 2^bitLength i := Nat.le_pow_clog (by decide) _
    exact ⟨s,.stop (hs.number.trans (Nat.div_eq_of_lt hu)),hs⟩
  | succ k ih =>
    have hv : 2^j ≤ i := le_of_not_gt (fun h ↦
      (show ¬bitLength i ≤ j by omega) (Nat.clog_le_of_le_pow h))
    have hn : (s 5).val ≠ 0 := by
      rw [hs.number]
      exact (Nat.div_pos hv (by positivity)).ne'
    obtain ⟨t,he,ht⟩ := ih (hs.next hw) (by omega)
    rw [show 5*(k+1)+1 = 2+3+(5*k+1) by omega]
    have hb : Does z digitLoop s (digitNext s) 2 := .seq (.op ..) (.op ..)
    exact ⟨t,.more hn hb he,ht⟩

def digitColumn : Block := digitInit ▷ .loop 5 digitLoop

theorem lengthColumn (hw : 0 < w) (b : ℕ) :
    Column w b 0 (radix b) (5*b+4) digitColumn bitLength := by
  intro base i s z _ hi hs
  have hb : bitLength i ≤ b := Nat.clog_le_of_le_pow hi
  obtain ⟨hc,hu⟩ := digitInitSpec hs z
  obtain ⟨t,hr,ht⟩ := digitLoopSpec hu hw (Nat.zero_add _) z
  exact ⟨t,_,.seq hc hr,by omega,ht.toScanState,ht.count⟩

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
