import FastCellPositions
import FastCellBank

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N x : ℕ} {M : Mem w}

namespace Cells.Corner
open Line Line.Fixed Level RegularCount
variable {C : ChartZ} {u : Box.Block} {h : Nodal.Address}

inductive Arg where
  | start | a | b | flag | px | py | qx | qy | zx | zy

def addr : Arg → ℕ
  | .start => 94
  | .a => 90
  | .b => 91
  | .flag => 96
  | .px => 127
  | .py => 128
  | .qx => 129
  | .qy => 130
  | .zx => 131
  | .zy => 132

def left (u : Box.Block) (h : Nodal.Address) := u.ranks.getD h.first 0
def right (u : Box.Block) (h : Nodal.Address) := u.ranks.getD h.stop 0
def point (u : Box.Block) (i : ℕ) := u.reserved.getD i (0,0)

def inputs (N x : ℕ) (C : ChartZ) (h : Nodal.Address) (u : Box.Block) : Arg → ℤ
  | .start => C.o.1
  | .a => C.s.a
  | .b => C.s.b
  | .flag => if Axes.swap N x C then 1 else 0
  | .px => (point u (left u h)).1
  | .py => (point u (left u h)).2
  | .qx => (point u (left u h+1)).1
  | .qy => (point u (left u h+1)).2
  | .zx => (point u (right u h-1)).1
  | .zy => (point u (right u h-1)).2

theorem bounded (hc : Axes.Bounds N x C) (hv : Small N u) (h : Nodal.Address) (i : Arg) :
    Width.Small (151*precision N) (inputs N x C h u i) := by
  have ht := hc.valid.size
  unfold Online.chartSize at ht
  have hm : precision N ≤ 151*precision N := by omega
  cases i with
  | start | a | b => simp only [inputs]; apply scalarFromAbs; omega
  | flag =>
    rw [inputs]
    split
    · exact (fitsNat (Nat.one_le_two_pow (n:=151*precision N))).frac.den
    · exact scalarZero _
  | px => exact (hv.points (left u h)).1.up hm
  | py => exact (hv.points (left u h)).2.up hm
  | qx => exact (hv.points (left u h+1)).1.up hm
  | qy => exact (hv.points (left u h+1)).2.up hm
  | zx => exact (hv.points (right u h-1)).1.up hm
  | zy => exact (hv.points (right u h-1)).2.up hm

def valuesAt (M : Mem w) (u : Box.Block) : List ℤ :=
  let p := point u (M 124).val
  let q := point u (M 125).val
  let z := point u (M 126).val
  [p.1,p.2,q.1,q.2,z.1,z.2]

theorem load (hw : 0 < w) (hc : Batch.results M 88 (Axes.chartFields C))
    (hf : Batch.results M 96 (Axes.values N x C))
    (hp : Positions.Correct M (left u h) (right u h))
    (hi : Batch.results M 127 (valuesAt M u)) :
    Inputs addr (inputs N x C h u) 133 M := by
  rw [valuesAt,hp.first,hp.second,hp.last] at hi
  obtain ⟨_,_,ha,hb,_,_,ho,_⟩ := hc
  obtain ⟨h0,h1,h2,h3,h4,h5,_⟩ := hi
  intro i
  cases i <;> simp only [addr,inputs,Cells.stored hw ha,Cells.stored hw hb,Cells.stored hw ho,Cells.stored hw hf.1,
    Cells.stored hw h0,Cells.stored hw h1,Cells.stored hw h2,Cells.stored hw h3,Cells.stored hw h4,Cells.stored hw h5] <;> decide

end Cells.Corner
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
