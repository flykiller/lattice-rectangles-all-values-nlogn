import FastIndexColumnCode

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N d D e x i : ℕ} {M : Mem w}

open Line Line.Fixed Level Transfer Safe

def shiftAt (N i : ℕ) := i * Nat.clog 2 N.sqrt / 5

theorem layerWidth (hn : 2^32 ≤ N) (hi : 2 ≤ i) (hj : i ≤ 4) :
    (balanced N).leaf ≤ 2^shiftAt N i ∧ 2^shiftAt N i ≤ N.sqrt := by
  let q := Nat.clog 2 N.sqrt
  have ht : 1 < N.sqrt := by
    by_contra! h
    have hh := Nat.lt_succ_sqrt N
    have := Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ h)
    omega
  have hp : 0 < q := Nat.clog_pos (by decide) ht
  have hu := Nat.mul_le_mul_right q hj
  refine ⟨Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (Nat.mul_le_mul_right q hi)),?_⟩
  have he : shiftAt N i < q := by change i*q/5 < q; omega
  by_contra! h
  exact not_le.mpr he ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h.le)

theorem shiftRoom (hn : 2^32 ≤ N) (hw : 7*precision N ≤ w)
    (hi : 2 ≤ i) (hj : i ≤ 4) : shiftAt N i < w := by
  have hd := (layerWidth hn hi hj).2
  have hg := (indexRoom hn (gridAll N).1 hd hw).1
  by_contra! h
  exact not_le.mpr (hd.trans_lt hg) (Nat.pow_le_pow_right (by decide) h)

/-- The top level uses D = 0. Shifting by the grid exponent gives the
    same zero base as natural division by zero for every actual endpoint. -/
theorem highShift (he : e ≤ N.sqrt) (d : ℕ) :
    enabled d (2^gridShift N) e ↔ enabled d 0 e := by
  have hp := (gridAll N).2
  have hf : floorBlock d e ≤ N :=
    (floorLe d e).trans (he.trans (Nat.sqrt_le_self N))
  have hg : floorBlock d e < 2^gridShift N := by change floorBlock d e < grid N; omega
  rw [enabled,enabled,Nat.div_eq_of_lt hg,zero_mul,mul_zero]

theorem IndexResult.high (h : IndexResult N x d (2^gridShift N) e M)
    (he : e ≤ N.sqrt) : IndexResult N x d 0 e M := by
  refine ⟨⟨h.zero,h.row,h.block,?_⟩,h.column,h.offset⟩
  rw [h.skip,highShift he]

theorem indexSpace (hn : 2^32 ≤ N) (hw : 7*precision N ≤ w) :
    131072*N < 2^w := by
  have hp := (RegularCount.largeGrid hn).room
  have hs : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
  have hx : 131072*N ≤ 2^(17 + precision N) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (by omega : N ≤ 2^precision N)
  exact hx.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

def readEntry (N x d : ℕ) (M : Mem w) (V : Box.Store) (H : Index) (T : BankZ) :
    Option Level.Part :=
  if (M 18).val = 0 then none
  else
    let z := entryAt N d H T (M 20).val
    some ⟨z.2,(Level.gather N V x (denominator N) z.1).data⟩

theorem IndexResult.access (h : IndexResult N x d D e M) (hn : 2^32 ≤ N)
    (hw : 7*precision N ≤ w) (hx : x < grid N) (hd : (balanced N).leaf ≤ d)
    (he : e ≤ N.sqrt) (V : Box.Store) (H : Index) (T : BankZ) :
    readEntry N x d M V H T = (Level.access N V H T x d D (floorBlock d e)).data := by
  have hp := (balanced N).pos.trans_le hd
  rw [selectedEntry hn hx hp he,readEntry]
  by_cases ha : enabled d D e
  · have hh := (offsetLt hn hx hp ha he).trans_le (Line.localSlotsBound hn hd)
    rw [ite_eq_right (mt h.skip.mp (not_not.mpr ha)),ite_eq_right ha,h.offset,
      valNat (hh.trans (indexSpace hn hw))]
  · rw [ite_eq_left (h.skip.mpr ha),ite_eq_left (not_not.mp ha)]

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
