import FastIndexColumn

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b N a d D e x u v : ℕ} {s : Bank w} {M : Mem w}

open Line Line.Fixed Level Transfer Assignment

/-- 9 holds the sample coordinate, 13 the number of columns and 14 the
    grid shift. The last two cells are the column and the flat address. -/
def columnScript : List Assignment :=
  [.binary 9 13 19 .mul,
   .binary 19 14 19 (.op .shr),
   .binary 15 16 20 (.op .lt),
   .binary 16 20 20 (.op .sub),
   .binary 20 13 20 .mul,
   .binary 20 19 20 (.op .add)]

structure ColumnInput (N x d : ℕ) (M : Mem w) : Prop where
  sample : M 9 = (x:Word w)
  stride : M 13 = (Level.slots N d:Word w)
  shift : M 14 = (gridShift N:Word w)

structure IndexResult (N x d D e : ℕ) (M : Mem w) : Prop extends RowResult d D e M where
  column : M 19 = (blockColumn N x d:Word w)
  offset : M 20 = (blockOffset N x d e:Word w)

theorem columnState (hc : ColumnInput N x d M) (hr : RowResult d D e M)
    (he : e < 2^w) (hp : x*Level.slots N d < 2^w) (hg : gridShift N < w) :
    IndexResult N x d D e (execute M columnScript) := by
  have hh : colCommand (M 9) (M 13) (M 14) = (blockColumn N x d:Word w) := by
    rw [hc.sample,hc.stride,hc.shift,colCommandEq hp hg]
  refine ⟨⟨hr.zero,hr.row,hr.block,hr.skip⟩,hh,?_⟩
  change offsetCommand (M 15) (M 16) (M 13) (colCommand (M 9) (M 13) (M 14)) = _
  rw [hr.zero,hr.row,hh,hc.stride,offsetCommandEq he]

def indexScript := blockScript ++ columnScript

theorem indexState (hi : RowInput e u v M) (hc : ColumnInput N x (2^u) M)
    (he : e < 2^w) (hu : u < w) (hv : v < w)
    (hp : x*Level.slots N (2^u) < 2^w) (hg : gridShift N < w) :
    IndexResult N x (2^u) (2^v) e (execute M indexScript) := by
  have ht : ColumnInput N x (2^u) (execute M blockScript) :=
    ⟨hc.sample,hc.stride,hc.shift⟩
  exact columnState ht (blockState hi he hu hv) he hp hg

theorem indexLen (a : ℕ) : (Assignment.program a indexScript).len = 2*ticks a+778 := by
  simp only [indexScript,blockScript,columnScript,List.cons_append,List.nil_append,
    Assignment.program,Assignment.emit,Code.len,stepAtLen,Arithmetic.emit,Block.len,
    addressAtLen,storeAtLen]
  have := ticksEq a
  omega

theorem indexRuns (ht : ArithmeticTables m N b M) (hs : Registers N b s) (hn : 2^32 ≤ N)
    (hb : b < w) (ha : w ≤ b*count a) (hw : 7*precision N ≤ w)
    (hi : RowInput e u v M) (hc : ColumnInput N x (2^u) M) (hx : x < grid N)
    (he : e ≤ N.sqrt) (hd : 2^u ≤ N.sqrt) (hu : u < w) (hv : v < w) :
    ∃ t T, Run m (Assignment.program a indexScript) s M t T (2*ticks a+778) ∧
      Registers N b t ∧ ArithmeticTables m N b T ∧ IndexResult N x (2^u) (2^v) e T ∧
      ∀ i ≥ 21, T i = M i := by
  have hl : Assignment.slots indexScript ≤ 21 := by decide
  obtain ⟨t,hj,hs',ht'⟩ := programSpec ht hs hb ha (hl.trans (by omega : 21 ≤ N))
  obtain ⟨he',hg,hp⟩ := indexRoom hn hx hd hw
  rw [indexLen] at hj
  exact ⟨t,_,hj,hs',ht',indexState hi hc (he.trans_lt he') hu hv hp hg,
    fun _ hi ↦ preserved (hl.trans hi)⟩

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
