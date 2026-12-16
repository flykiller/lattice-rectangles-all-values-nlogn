import FastIndexRowCode
import FastChartIndexBound

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N d e x : ℕ} 

open Line Line.Fixed Level Transfer RegularCount

def gridShift (N : ℕ) := Nat.clog 2 ((3*N+1)/2+1)

theorem indexRoom (hn : 2^32 ≤ N) (hs : x < grid N) (hd : d ≤ N.sqrt)
    (hw : 7*precision N ≤ w) :
    N.sqrt < 2^w ∧ gridShift N < w ∧ x*Level.slots N d < 2^w := by
  have g := largeGrid hn
  have hp := g.room
  have hg := gridFits g.prec
  have hq : gridShift N ≤ 2*precision N :=
    le_of_not_gt fun h ↦ not_lt_of_ge hg (Nat.pow_lt_pow_right (by decide) h)
  have hc : Level.slots N d ≤ 2^(4+2*precision N+2*precision N) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) g.root) (g.localBound hd).2
  have hm := Nat.mul_le_mul (hs.le.trans hg) hc
  rw [← pow_add] at hm
  exact ⟨g.root.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)),by omega,
    hm.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

def colCommand (x n g : Word w) : Word w := alu .shr (x*n) g
def offsetCommand (z r n c : Word w) : Word w :=
  alu .add (alu .sub r (alu .lt z r) * n) c

theorem colCommandEq (hp : x*Level.slots N d < 2^w) (hg : gridShift N < w) :
    colCommand (x:Word w) (Level.slots N d:Word w) (gridShift N:Word w) =
      (blockColumn N x d : Word w) := by
  rw [colCommand,← Nat.cast_mul,shrinkEq hp hg]
  rfl

theorem offsetCommandEq (he : e < 2^w) (N x d : ℕ) :
    offsetCommand 0 (blockRow d e:Word w) (Level.slots N d:Word w)
      (blockColumn N x d:Word w) = (blockOffset N x d e:Word w) := by
  have ht : blockRow d e < 2^w :=
    (Nat.div_le_self _ _).trans_lt ((Nat.sub_le ..).trans_lt he)
  change alu .add (minusOneWord (blockRow d e:Word w) * _) _ = _
  rw [addEq,minusOneEq ht,← Nat.cast_mul,← Nat.cast_add]
  rfl

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
