import FastReapComplete
import FastSpaceChooseBranch
import FastScanStep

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
namespace Whole
open Service.Choose
variable {r t : Bank w} {b D E : ℕ} {u : Fragment} {v : Code}
namespace Short
variable {n : ℕ}

/-- A fixed finite list produced by the exact formula. Only the first N
    entries are written in this branch, including the empty prefix. -/
def cell (L i : ℕ) := ((Signal.direct L).getD i 0).toNat

theorem correct (hi : i < L) :
    cell L i = (Rectangles.Geometry.rectangles (i+1)).card := by
  rw [cell,(Signal.directCorrect L).2 i hi,Int.toNat_natCast]

theorem agrees (h : N ≤ L) (hi : i < N) : (cell L i:ℤ) = (Signal.run N).getD i 0 := by
  rw [correct (hi.trans_le h),(Signal.complete N).2 i hi]

def put (i n : ℕ) := Code.cpu (constant n ▷ .op .bor 2 4 4) ⋆ₘ storeAt i
def testAt (i : ℕ) := Code.cpu (constant i ▷ .op .lt 6 4 0)
def writeAt (L i : ℕ) := testAt i ⋆ₘ .guard 6 (put i (cell L i))

theorem putLen (i n : ℕ) : (put i n).len = n+3+(i+3) := by
  rw [put,Code.len,Code.len,Block.len,Service.Choose.length,Block.len,storeAtLen]

theorem testLen (i : ℕ) : (testAt i).len = i+3 := by
  rw [testAt,Code.len,Block.len,Service.Choose.length,Block.len]

theorem writeLen (L i : ℕ) : (writeAt L i).len = i+3+(cell L i+3+(i+3)+1) := by
  rw [writeAt,Code.len,testLen,Code.len,putLen]

theorem putRun (hi : i < m) (hm : m ≤ 2^w) (s : Bank w) (M : Mem w) (n : ℕ) :
    ∃ t, Run m (put i n) s M t (Function.update M i (n:Word w)) (put i n).len ∧ t 0 = s 0 := by
  let t := gate (staged s (n:Word w)) .bor 2 4 4
  have ha : Run m (.cpu (constant n ▷ .op .bor 2 4 4)) s M t M (n+3) :=
    .cpu (.seq (i:=n+2) (j:=1) (Service.Choose.literal s (M 0) n) (.op ..))
  have hb : t 2 = (n:Word w) := copyEq _
  have hh := storeAtSpec t M hi hm
  rw [hb] at hh
  rw [putLen]
  exact ⟨_,ha.seq hh,rfl⟩

end Short
end Whole
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
