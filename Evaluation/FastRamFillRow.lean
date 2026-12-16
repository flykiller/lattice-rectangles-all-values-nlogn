import FastRamFill

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b off i j k : ℕ} {M L : Mem w} {s : Bank w}

def fillRow : Code := .loop 1 (.write 5 2 ⋆ₘ .cpu updateCell)

theorem CellState.leftVal (hs : CellState b off i j s) (hl : Layout w m b off) :
    (s 1).val = radix b-j := by
  rw [hs.left,valNat ((Nat.sub_le _ _).trans_lt hl.small)]

-- One write and four register instructions per entry. The loop contributes a
-- test, a reset and a back edge per pass plus the final test.
theorem fillRowSpec (hl : Layout w m b off) (hi : i < radix b)
    (hs : CellState b off i j s) (hf : Filled b off (i*radix b+j) M L)
    (hk : j+k = radix b) :
    ∃ t T, Run m fillRow s L t T (8*k+1) ∧ CellState b off i (radix b) t ∧
      Filled b off (i*radix b+radix b) M T := by
  induction k generalizing j s L with
  | zero =>
    rw [Nat.add_zero] at hk
    subst j
    exact ⟨s,L,.stop (by rw [hs.leftVal hl,Nat.sub_self]),hs,hf⟩
  | succ k ih =>
    have hj : j < radix b := by omega
    have hu := hl.addr hi hj
    have ha : (s 5).val = off+(i*radix b+j) := by
      rw [hs.cursor,valNat (hu.trans_le hl.fits)]
    have hv : (s 1).val ≠ 0 := by rw [hs.leftVal hl]; omega
    let L' := Function.update L (s 5).val (s 2)
    have hh : Filled b off (i*radix b+(j+1)) M L' := by
      unfold L'
      rw [ha,hs.acc]
      exact hf.push hj
    obtain ⟨t,T,hr,ht,hn⟩ := ih (hs.advance hj) hh (by omega)
    rw [show 8*(k+1)+1 = (1+4)+3+(8*k+1) by omega]
    exact ⟨t,T,.more hv (.seq (.write s L 5 2 (ha.trans_lt hu))
      (.cpu (updateCellSpec s (L' 0)))) hr,ht,hn⟩

def rowInit : Block := .one 1 ▷ .op .shl 1 1 6 ▷ .op .sub 2 2 2
def rowState (s : Bank w) := gate (gate (set s 1 (wrap w 1)) .shl 1 1 6) .sub 2 2 2
def rowEnd : Block := .one 3 ▷ .op .add 4 4 3 ▷ .op .sub 0 0 3
def rowNext (s : Bank w) := gate (gate (set s 3 (wrap w 1)) .add 4 4 3) .sub 0 0 3

theorem rowInitSpec (s : Bank w) (z : Word w) : Does z rowInit s (rowState s) 3 :=
  .seq (.one ..) (.seq (.op ..) (.op ..))

theorem rowEndSpec (s : Bank w) (z : Word w) : Does z rowEnd s (rowNext s) 3 :=
  .seq (.one ..) (.seq (.op ..) (.op ..))

theorem RowStart.first (hs : RowStart b off i s) (hl : Layout w m b off) :
    CellState b off i 0 (rowState s) := by
  refine ⟨⟨hs.remaining,hs.row,hs.shift,hs.base⟩,hs.cursor,?_,?_⟩
  · change alu .shl (wrap w 1) (s 6) = _
    rw [shiftLeft _ _ (hs.shift.trans_lt hl.shift),hs.shift,wrapEq,Nat.cast_one,one_mul,
      Nat.sub_zero]
  · change alu .sub (s 2) (s 2) = _
    simp [subEq]

theorem CellState.next (hs : CellState b off i (radix b) s) (hi : i < radix b) :
    RowStart b off (i+1) (gate (rowNext s) .sub 3 3 3) := by
  refine ⟨⟨?_,?_,hs.shift,hs.base⟩,?_⟩
  · change alu .sub (s 0) (wrap w 1) = _
    rw [hs.remaining,subEq,wrapEq,← Nat.cast_sub (show 1 ≤ radix b-i by omega)]
    congr 1
  · change alu .add (s 4) (wrap w 1) = _
    rw [hs.row,addEq,wrapEq,Nat.cast_add]
  · change s 5 = _
    rw [hs.cursor,Nat.succ_mul]

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
