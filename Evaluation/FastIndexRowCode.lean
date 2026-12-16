import FastIndexRow

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b N a e u v : ℕ} {s : Bank w} {M : Mem w}

open Line Line.Fixed Level Transfer Assignment

/-- 10 stores the endpoint. 11 and 12 hold the two shifts. The subtraction
    from the endpoint saturates at zero, including the empty left prefix. -/
def blockScript : List Assignment :=
  [.literal 15 0,
   .binary 15 10 16 (.op .lt),
   .binary 10 16 16 (.op .sub),
   .binary 16 11 16 (.op .shr),
   .binary 16 11 17 (.op .shl),
   .binary 17 12 18 (.op .shr),
   .binary 18 12 18 (.op .shl),
   .binary 17 18 18 (.op .sub)]

structure RowInput (e u v : ℕ) (M : Mem w) : Prop where
  endpoint : M 10 = (e:Word w)
  low : M 11 = (u:Word w)
  high : M 12 = (v:Word w)

structure RowResult (d D e : ℕ) (M : Mem w) : Prop where
  zero : M 15 = 0
  row : M 16 = (blockRow d e : Word w)
  block : M 17 = (floorBlock d e : Word w)
  skip : (M 18).val = 0 ↔ ¬ enabled d D e

theorem blockState (hi : RowInput e u v M) (he : e < 2^w) (hu : u < w) (hv : v < w) :
    RowResult (2^u) (2^v) e (execute M blockScript) := by
  refine ⟨rfl,?_,?_,?_⟩
  · change rowCommand (M 10) (M 11) = _
    rw [hi.endpoint,hi.low,rowCommandEq he hu]
  · change floorCommand (M 10) (M 11) = _
    rw [hi.endpoint,hi.low,floorCommandEq he hu]
  · change (diffCommand (M 10) (M 11) (M 12)).val = 0 ↔ _
    rw [hi.endpoint,hi.low,hi.high,diffCommandEq he hu hv,skipDiffEq he]

theorem blockRuns (ht : ArithmeticTables m N b M) (hs : Registers N b s) (hn : 19 ≤ N)
    (hb : b < w) (ha : w ≤ b*count a) (hi : RowInput e u v M)
    (he : e < 2^w) (hu : u < w) (hv : v < w) :
    ∃ t T, Run m (Assignment.program a blockScript) s M t T (Assignment.program a blockScript).len ∧
      Registers N b t ∧ ArithmeticTables m N b T ∧ RowResult (2^u) (2^v) e T ∧
      ∀ i ≥ 19, T i = M i := by
  have hl : Assignment.slots blockScript ≤ 19 := by decide
  obtain ⟨t,hj,hs',ht'⟩ := programSpec ht hs hb ha (hl.trans hn)
  exact ⟨t,_,hj,hs',ht',blockState hi he hu hv,fun _ hi ↦ preserved (hl.trans hi)⟩

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
