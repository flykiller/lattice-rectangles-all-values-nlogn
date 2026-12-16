import FastStoreTips
import FastCellBank

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

namespace BSize
open Codec Cells.Calc
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt
variable {c : ChartZ}

theorem coordWords {v : VecZ} (h : v.1.natAbs ≤ B) (g : v.2.natAbs ≤ B) :
    Enclosed (B+2) (Codec.vec.pack v) :=
  Enclosed.cons (Enclosed.single (g.trans (Nat.le_succ _)) (Nat.succ_pos _))
    (h.trans (by omega))

theorem chartWords (h : Online.chartSize c ≤ B) :
    Enclosed (5*B+12) (Codec.chart.pack c) := by
  unfold Online.chartSize at h
  have ha := scalarNat (show c.s.A ≤ B by omega)
  have hb := scalarNat (show c.s.B ≤ B by omega)
  have hv := coordWords (v := (c.s.a,c.s.b)) (B := B) (by exact show c.s.a.natAbs ≤ B by omega)
    (by exact show c.s.b.natAbs ≤ B by omega)
  have ho := coordWords (v := c.o) (B := B) (by omega) (by omega)
  have hp := coordWords (v := (c.j,c.k)) (B := B) (by exact show c.j.natAbs ≤ B by omega)
    (by exact show c.k.natAbs ≤ B by omega)
  exact (((ha.joined hb).joined hv).joined (ho.joined hp)).up (by omega)

theorem headerWords {h : Level.Header} (ht : h.shape.1 ≤ B) (hu : h.shape.2 ≤ B)
    (hx : h.address.code.1.1.natAbs ≤ B) (hy : h.address.code.1.2.natAbs ≤ B)
    (ha : h.address.first ≤ B) (hb : h.address.stop ≤ B) :
    Enclosed (5*B+12) (Codec.header.pack h) := by
  have hs := (scalarNat ht).joined (scalarNat hu)
  have hc := (coordWords (v := h.address.code.1) hx hy).joined (flagWord h.address.code.2)
  exact (hs.joined (hc.joined ((scalarNat ha).joined (scalarNat hb)))).up (by omega)

def maxField (N : ℕ) := 2^(152*precision N)

theorem headerLimit (hn : 2^32 ≤ N) (h : Online.chartSize c ≤ 2^(151*precision N)) :
    Enclosed (5*maxField N+12) (Codec.header.pack (OrderRead.pageHeader N c)) := by
  have hp := precisionPos N
  unfold Online.chartSize at h
  have ha : c.s.A ≤ 2^(151*precision N) := by omega
  have hb : c.s.B ≤ 2^(151*precision N) := by omega
  have hz := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ha
  have hz' := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hb
  obtain ⟨hl,hr⟩ := OrderRead.code N (Nat.clog 2 c.s.A,Nat.clog 2 c.s.B) c.s.a c.s.b hz hz' ha
  have hm : 151*precision N ≤ maxField N :=
    le_trans (by omega : 151*precision N ≤ 152*precision N) Nat.lt_two_pow_self.le
  have hu : 2^(151*precision N+1) ≤ maxField N :=
    Nat.pow_le_pow_right (by decide) (by omega : 151*precision N+1 ≤ 152*precision N)
  have ht : 2^precision N ≤ maxField N :=
    Nat.pow_le_pow_right (by decide) (by omega : precision N ≤ 152*precision N)
  obtain ⟨hf,hs⟩ := Corner.address hn c
  exact headerWords (hz.trans hm) (hz'.trans hm) (hl.trans hu) (hr.trans hu)
    (hf.trans ht) (hs.trans ht)

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
