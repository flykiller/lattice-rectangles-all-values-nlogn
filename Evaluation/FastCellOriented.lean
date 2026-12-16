import FastCellAxesMachine
import FastCellSnap

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N x : ℕ} {M : Mem w}

namespace Cells.Rounded
open Line Line.Fixed Level RegularCount Axes
open TransferWidth (Scalar)
variable {C : ChartZ}

inductive Arg where
  | flag | ox | oy | ax | ay | bx | byCoord | factor

def addr : Arg → ℕ
  | .flag => 96
  | .ox => 97
  | .oy => 98
  | .ax => 99
  | .ay => 100
  | .bx => 101
  | .byCoord => 102
  | .factor => 86

def inputs (N x : ℕ) (C : ChartZ) : Arg → ℤ
  | .flag => if swap N x C then 1 else 0
  | .ox => (origin N x C).1
  | .oy => (origin N x C).2
  | .ax => (Axes.first N x C).1
  | .ay => (Axes.first N x C).2
  | .bx => (Axes.second N x C).1
  | .byCoord => (Axes.second N x C).2
  | .factor => 2^Box.bits N

theorem bounded (h : Axes.Bounds N x C) (i : Arg) :
    Width.Small (755*precision N) (inputs N x C i) := by
  obtain ⟨ho,ha,hb⟩ := h.axes
  cases i with
  | flag =>
    rw [inputs]
    split
    · exact (fitsNat (Nat.one_le_two_pow (n:=755*precision N))).frac.den
    · exact scalarZero _
  | ox => exact ho.1
  | oy => exact ho.2
  | ax => exact ha.1
  | ay => exact ha.2
  | bx => exact hb.1
  | byCoord => exact hb.2
  | factor => exact (scalarPowTwo _).up (h.coords.boxBits.trans (by omega))

theorem load (hw : 0 < w) (h : Batch.results M 96 (Axes.values N x C))
    (hf : M 86 = (2:Word w)^Box.bits N) : Inputs addr (inputs N x C) 110 M := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,_⟩ := h
  intro i
  cases i <;> simp only [addr,inputs,stored hw h0,stored hw h1,stored hw h2,stored hw h3,
    stored hw h4,stored hw h5,stored hw h6,Int.cast_pow,Int.cast_ofNat,hf] <;> decide

def aTerm : PairTerm Arg := (.input .ax,.input .ay)
def bTerm : PairTerm Arg := (.input .bx,.input .byCoord)
def oTerm : PairTerm Arg := (.input .ox,.input .oy)
def divisor := switchPair (.input .flag) bTerm aTerm
def other := switchPair (.input .flag) aTerm bTerm

theorem divisorEq (N x : ℕ) (C : ChartZ) :
    pairEval (inputs N x C) divisor = Axes.first N x (oriented N x C) := by
  have he : Formula.eval (inputs N x C) (.input .flag) = if swap N x C then 1 else 0 := rfl
  rw [divisor,switchEval he,orientEq]
  split <;> rfl

theorem otherEq (N x : ℕ) (C : ChartZ) :
    pairEval (inputs N x C) other = Axes.second N x (oriented N x C) := by
  have he : Formula.eval (inputs N x C) (.input .flag) = if swap N x C then 1 else 0 := rfl
  rw [other,switchEval he,orientEq]
  split <;> rfl

theorem originEq (N x : ℕ) (C : ChartZ) :
    pairEval (inputs N x C) oTerm = origin N x (oriented N x C) := by
  rw [orientEq]
  split <;> rfl

theorem divisorValid (N x : ℕ) (C : ChartZ) : pairValid (inputs N x C) divisor := by
  apply switchValid <;> simp [pairValid,bTerm,aTerm]

theorem otherValid (N x : ℕ) (C : ChartZ) : pairValid (inputs N x C) other := by
  apply switchValid <;> simp [pairValid,bTerm,aTerm]

theorem nonzero (h : Axes.Bounds N x C) : pairEval (inputs N x C) divisor ≠ 0 := by
  rw [divisorEq]
  exact h.orient.nonzero

def key (N x : ℕ) (C : ChartZ) := Box.key N x (denominator N) (oriented N x C)

theorem keyBound (h : Axes.Bounds N x C) :
    Bounded (2268*precision N) (key N x C).1 ∧ Bounded (2268*precision N) (key N x C).2 := by
  obtain ⟨ho,ha,hb⟩ := h.orient.axes
  have hp := h.coords.room
  have hd := h.orient.nonzero
  have hm := h.coords.boxBits.trans (show 5*(151*precision N) ≤ 755*precision N by omega)
  exact ⟨(RegularCount.snap hm ho ha hd).up (by omega),(RegularCount.snap hm hb ha hd).up
    (by omega)⟩

end Cells.Rounded
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
