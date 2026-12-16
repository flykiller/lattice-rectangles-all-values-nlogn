import FastInterpScan
namespace Rectangles.Analysis.Digits.Fast.InterpWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits powSmall)
open Tensor (Cap)
open TransferWidth
open Series (Fraction)
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources LeafBank.material RegData.vector
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool}
open Tensor (capOne capTwo capFour)
open Online
variable {z : Row}

structure Data (N L : ℕ) : Prop where
  room : 32 ≤ L
  prec : precision N+6 ≤ L
  steps : orders ≤ L
  row : Words.rowSigned N ≤ L
  bits : coeffBits N+2 ≤ L
  root : Cap N.sqrt L
  mesh : Cap (grid N) L
  den : Cap (denominator N) L
  angle : Cap (tagCap N) (5*L)
  idx : Cap (indexCap N) (3*L)
  phase : Cap (spanCap N) (12*L)
  comp : Cap (componentCap N) (25*L)
  center : Cap (Center.size N (denominator N)) (3*L)

theorem data (hn : 2^32 ≤ N) (hs : Size N L) (hf : WidthProof.factor*precision N ≤ L) :
    Data N L := by
  have hp := hs.prec
  have hl := hs.room
  have ht : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have ho : orders ≤ WidthProof.factor := by
    unfold WidthProof.factor
    iterate 4 apply le_trans _ (Nat.le_add_right _ _)
    omega
  have hm := ho.trans ((Nat.le_mul_of_pos_right _ ht).trans hf)
  have hr : Cap N.sqrt L := le_trans (Nat.sqrt_le_self N)
    (Tensor.Cap.enlarge (show Cap N (precision N) from precisionBound N) (by omega))
  have hg : Cap (grid N) L := (gridBounds N (by omega)).2.1.trans
    ((capFour.times (show Cap N (precision N) from precisionBound N)).enlarge (by omega))
  have hd : Cap (denominator N) L :=
    Tensor.Cap.enlarge (i:=precision N+1) (Center.gridUpper N) (by omega)
  have hz : Cap (Short.modulus N).natAbs L := absCap (TransferWidth.modulus hn hs)
  have h9 : Cap 9 4 := by unfold Cap; decide
  have h16 : Cap 16 4 := by unfold Cap; decide
  have h69 : Cap 69 7 := by unfold Cap; decide
  have hc : Cap (Nat.clog 2 (N+2)) L :=
    (show Cap (precision N) (precision N) from Nat.lt_two_pow_self.le).enlarge (by omega)
  have htag' : Cap (tagCap N) (5*L) := by
    have hu := (((hg.plus hd).plus ((capTwo.times (hg.plus capOne)).times
      ((h16.times hr).times (capTwo.times hr)))).plus capOne)
    exact ((capTwo.times (hu.times hr)).plus hu).enlarge (by omega)
  have hi : Cap (indexCap N) (3*L) := (hr.plus (hr.times hr)).enlarge (by omega)
  have hk : Cap (stepCap N) (7*L) :=
    (htag'.plus ((htag'.plus htag').times hr)).enlarge (by omega)
  have hv : Cap (spanCap N) (12*L) :=
    ((((hi.times ((capTwo.times hc).plus h69)).times hd)).plus
      ((((hg.times hi).plus (hk.times hd)).times h9).times hz)).enlarge (by omega)
  have hy := (hv.times hv).plus (hv.times hv)
  have hx : Cap (componentCap N) (25*L) :=
    max_le (hv.enlarge (by omega)) ((hy.plus hy).enlarge (by omega))
  exact ⟨hl,hp,hm,(WidthProof.sizes hn).row.trans hf,hs.scale,hr,hg,hd,htag',hi,hv,hx,
    ((h9.times hd).times hd).enlarge (by omega)⟩

theorem Data.orderCap (h : Data N L) : Cap orders L :=
  (show Cap orders orders from Nat.lt_two_pow_self.le).enlarge h.steps

theorem Data.division (h : Data N L) (hz : Cap t (12*L)) : Cap (divCap N t) (55*L) := by
  have := h.room
  have hv := h.comp
  have hh := hz.times hv
  exact ((capTwo.times ((hh.plus hh).times (h.idx.plus capOne))).plus
    ((capFour.times (h.root.plus capOne)).times ((hv.times hv).plus (hv.times hv)))).enlarge (by omega)
