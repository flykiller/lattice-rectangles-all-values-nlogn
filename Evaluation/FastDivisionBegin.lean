import FastDivisionColumn

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N b base : ℕ} {s : Bank w}

def startTables : Block :=
  .op .add 4 0 7 ▷ .op .sub 1 1 1 ▷ .one 0 ▷ .op .shl 0 0 6
def firstTable (s : Bank w) :=
  gate (set (gate (gate s .add 4 0 7) .sub 1 1 1) 0 (wrap w 1)) .shl 0 0 6

def resetLength : Block := .one 0 ▷ .op .shl 0 0 6
def secondTable (s : Bank w) := gate (set s 0 (wrap w 1)) .shl 0 0 6

theorem radixVal {x : Word w} (hx : x.val = b) (hb : b < w) :
    (alu .shl (wrap w 1) x).val = radix b := by
  have hh : radix b < 2^w := Nat.pow_lt_pow_right (by decide) hb
  rw [shiftLeft _ _ (hx.trans_lt hb),hx,wrapEq,Nat.cast_one,one_mul,valNat hh]

theorem startTablesSpec (hs : Registers N b s) (h0 : (s 0).val = N)
    (ht : tableSpace N < 2^w) (hb : b < w) (z : Word w) :
    Does z startTables s (firstTable s) 4 ∧
      ScanState b (tableSpace N) (radix b) 0 (firstTable s) := by
  refine ⟨.seq (.op ..) (.seq (.op ..) (.seq (.one ..) (.op ..))),
    radixVal hs.shift hb,clear (gate s .add 4 0 7) 1,?_,hs.shift⟩
  have ha : s 0 = (N:Word w) := by rw [← h0,castVal]
  have hc : s 7 = ((N+2:ℕ):Word w) := by rw [← hs.base,castVal]
  change (alu .add (s 0) (s 7)).val = _
  rw [ha,hc,addEq,← Nat.cast_add,show N+(N+2) = tableSpace N by unfold tableSpace; omega,
    valNat ht,Nat.add_zero]

theorem resetLengthSpec (hs : ScanState b base (radix b) (radix b) s)
    (hb : b < w) (z : Word w) :
    Does z resetLength s (secondTable s) 2 ∧
      ScanState b base (2*radix b) (radix b) (secondTable s) := by
  refine ⟨.seq (.one ..) (.op ..),?_,hs.index,hs.cursor,hs.shift⟩
  rw [show 2*radix b-radix b = radix b by omega]
  exact radixVal hs.shift hb

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
