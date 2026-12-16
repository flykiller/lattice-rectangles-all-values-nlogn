import FastWholeResidue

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
namespace Unified

/-- All data for choosing the single program are fixed before the input N. -/
structure Plan where
  core : Fragment
  div : ℕ
  peak : ℕ
  cutoff : ℕ
  floor : ℕ
  scale : ℕ
  big : Reap.Large core div peak cutoff floor
  room : Room core div cutoff floor scale

theorem existsPlan : Nonempty Plan := by
  obtain ⟨u,c,K,L,B,h⟩ := Reap.large
  obtain ⟨a,hr⟩ := choose u c L B
  exact ⟨⟨u,c,K,L,B,a,h,hr⟩⟩

namespace Plan
variable (p : Plan)

def words (N : ℕ) := p.scale*precision N
def block := Whole.code p.core p.div p.cutoff p.scale
def program := p.block.program
noncomputable def memory (N : ℕ) := if N < p.cutoff then N+1 else Reap.memory N
def budget (N : ℕ) := p.cutoff+8+
  if N < p.cutoff then (Short.code p.cutoff).len+1
  else Reap.time p.core p.scale p.div*(N+1)*precision N

theorem wordPos (N : ℕ) : 0 < p.words N := p.room.widthPos N
theorem initVal (N : ℕ) : ((init (p.words N) N).reg 0).val = N := by
  change (wrap _ N).val = _
  exact Nat.mod_eq_of_lt (p.room.input N)

theorem positive (N : ℕ) : 0 < p.memory N := by
  unfold memory
  split
  · omega
  · exact Reap.positive _

def RunBlock (N : ℕ) :=
  let w := p.words N
  ∃ (t : Bank w) (T : Mem w) (j : ℕ),
    Run (p.memory N) p.block (init w N).reg (init w N).mem t T j ∧
    j+1 ≤ p.budget N ∧ Reap.Exit.correct N T

end Plan
end Unified
end Whole
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
