import FastCellOrder
import FastCellKey

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N x : ℕ} {M : Mem w}

namespace Cells.PlaneRead
open Line Line.Fixed Level RegularCount
open TransferWidth (Scalar)
variable {C : ChartZ} {u v : Level.Header}

inductive Arg where
  | radius | bits | fine | lenA | lenB | flag | ux | uy | vx | vy | ax | ay | bx | byCoord

def addr : Arg → ℕ
  | .radius => 49
  | .bits => 50
  | .ux => 82
  | .uy => 83
  | .vx => 84
  | .vy => 85
  | .fine => 87
  | .lenA => 88
  | .lenB => 89
  | .flag => 96
  | .ax => 110
  | .ay => 111
  | .bx => 112
  | .byCoord => 113

def inputs (N x : ℕ) (C : ChartZ) (u v : Level.Header) : Arg → ℤ
  | .radius => Short.radius N
  | .bits => precision N
  | .ux => u.address.code.1.1
  | .uy => u.address.code.1.2
  | .vx => v.address.code.1.1
  | .vy => v.address.code.1.2
  | .fine => fineZ N
  | .lenA => C.s.A
  | .lenB => C.s.B
  | .flag => if Axes.swap N x C then 1 else 0
  | .ax => (Rounded.key N x C).1.1
  | .ay => (Rounded.key N x C).1.2
  | .bx => (Rounded.key N x C).2.1
  | .byCoord => (Rounded.key N x C).2.2

theorem bounded (h : Axes.Bounds N x C) (hu : OrderRead.valid N u)
    (hv : OrderRead.valid N v) (i : Arg) : Width.Small (2268*precision N) (inputs N x C u v i) := by
  obtain ⟨ha,hb⟩ := Rounded.keyBound h
  have g := h.coords
  have hh := h.valid.size
  have hp := g.room
  unfold Online.chartSize at hh
  have hm : 151*precision N ≤ 2268*precision N := by omega
  have hk : 152*precision N ≤ 2268*precision N := by omega
  cases i with
  | radius => exact g.rad.up hm
  | bits => exact (scalarNat ((Nat.le_of_succ_le g.prec).trans Nat.lt_two_pow_self.le)).up hm
  | ux => exact hu.1.up hk
  | uy => exact hu.2.up hk
  | vx => exact hv.1.up hk
  | vy => exact hv.2.up hk
  | fine =>
    exact scalarNat (Nat.pow_le_pow_right (by decide)
      (show precision N/60 ≤ 2268*precision N by omega))
  | lenA => exact (scalarNat (by omega : C.s.A ≤ 2^(151*precision N))).up hm
  | lenB => exact (scalarNat (by omega : C.s.B ≤ 2^(151*precision N))).up hm
  | flag =>
    rw [inputs]
    split
    · exact (fitsNat (Nat.one_le_two_pow (n:=2268*precision N))).frac.den
    · exact scalarZero _
  | ax => exact ha.1
  | ay => exact ha.2
  | bx => exact hb.1
  | byCoord => exact hb.2

def codes (u v : Level.Header) :=
  [u.address.code.1.1,u.address.code.1.2,v.address.code.1.1,v.address.code.1.2]

structure Parameters (N x : ℕ) (C : ChartZ) (u v : Level.Header) (M : Mem w) : Prop where
  common : RequestRead.Parameters N x M
  pair : Batch.results M 82 (codes u v)
  factor : M 86 = (2:Word w)^Box.bits N
  fine : M 87 = (fineZ N:Word w)
  chart : Batch.results M 88 (Axes.chartFields C)

theorem Parameters.keep {T : Mem w} {k d : ℕ} (h : Parameters N x C u v M)
    (ht : Stable M T k d) (hk : 96 ≤ k) : Parameters N x C u v T :=
  ⟨h.common.keep ht (by omega),ht.results h.pair (by decide) (by simp [codes]; omega),
   (ht.before (by decide) (by omega)).trans h.factor,
   (ht.before (by decide) (by omega)).trans h.fine,
    ht.results h.chart (by decide) (by simpa [Axes.chartFields] using hk)⟩

theorem load (hw : 0 < w) (p : Parameters N x C u v M)
    (h96 : Batch.results M 96 (Axes.values N x C))
    (hk : Batch.results M 110 (Rounded.values (Rounded.key N x C))) :
    Inputs addr (inputs N x C u v) 114 M := by
  obtain ⟨h0,h1,h2,h3,_⟩ := p.pair
  obtain ⟨h4,h5,_⟩ := p.chart
  obtain ⟨h6,h7,h8,h9,_⟩ := hk
  intro i
  cases i <;> simp only [addr,inputs,stored hw h0,stored hw h1,stored hw h2,stored hw h3,
    stored hw h4,stored hw h5,stored hw h6,stored hw h7,stored hw h8,stored hw h9,
    stored hw h96.1,Int.cast_natCast,p.common.radius,p.common.bits,p.fine] <;> decide

end Cells.PlaneRead
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
