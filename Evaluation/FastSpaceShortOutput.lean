import FastSpaceChooseBranch

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k B C D K L R : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Service
open Line Line.Fixed RegularCount Tensor World World.Directory Setup Setup.SeriesWork
attribute [local irreducible] Directory.words Relocate.limit

namespace ShortRange
variable {u v : Code} {t : Bank w}

/-- Four unit denominators in a zero initialized memory. -/
def entry (i : ℕ) : Code := .cpu (addressAt i) ⋆ₘ .write 4 3

def prepare := entry 4 ⋆ₘ entry 9 ⋆ₘ entry 14 ⋆ₘ entry 19

def unitAt (M : Mem w) (i : ℕ) := Function.update M i (wrap w 1)

def output (M : Mem w) := unitAt (unitAt (unitAt (unitAt M 4) 9) 14) 19

def query : Code := .cpu (.one 4)

theorem entryLen (i : ℕ) : (entry i).len = i+3 := by
  rw [entry,Code.len,Code.len,Code.len,addressAtLen]

theorem prepareLen : prepare.len = 58 := by
  rw [prepare,Code.len,Code.len,Code.len,entryLen,entryLen,entryLen,entryLen]

theorem put (s : Bank w) (M : Mem w) (hi : i < m) (hm : m ≤ 2^w) :
    Run m (entry i) s M (scratch s i) (unitAt M i) (i+3) := by
  have he : (scratch s i 4).val = i := valNat (hi.trans_le hm)
  have hc := Run.write (scratch s i) M 4 3 (m := m) (he.trans_lt hi)
  rw [he] at hc
  have a : Run m (.cpu (addressAt i)) s M (scratch s i) M (i+2) :=
    .cpu (addressAtSpec s (M 0) i)
  have z := a.seq hc
  exact z

theorem prepared (s : Bank w) (M : Mem w) (h : 20 ≤ m) (hm : m ≤ 2^w) :
    ∃ t, Run m prepare s M t (output M) 58 := by
  have a := put s M (by omega : 4 < m) hm
  have b := put (scratch s 4) (unitAt M 4) (by omega : 9 < m) hm
  have c := put (scratch (scratch s 4) 9) (unitAt (unitAt M 4) 9) (by omega : 14 < m) hm
  have d := put (scratch (scratch (scratch s 4) 9) 14)
    (unitAt (unitAt (unitAt M 4) 9) 14) (by omega : 19 < m) hm
  exact ⟨_,a.seq (b.seq (c.seq d))⟩

theorem idle (s : Bank w) (M : Mem w) : Run m query s M (set s 4 (wrap w 1)) M 1 :=
  .cpu (.one ..)

end ShortRange
end Cells.Service

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
