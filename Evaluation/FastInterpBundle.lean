import FastPoleConvert
import FastInterpHalves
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
attribute [local irreducible] CyclicRow.build tables digits

def Packet (N L s d a c : ℕ) (p : Bool) (z : Row) (v : Series.Packet) :=
  let x := Interp.weight N p (Line.index z v.key.atTerm)
  let y := Interp.slopeZ N p z
  let g := Interp.inverseStep N s d a (Center.prepare N (denominator N) a) z
  let t := Series.ratio N s (denominator N) z
  Fr (25*L) t ∧ CyclicRow.Width.RoundRaw (26*L) (-t.re) t.den ∧
  v.key.atTerm ≤ N.sqrt ∧ Fr (27*L) v.key.offset ∧
  Fr (4*L) x.out ∧ Fr (4*L) y.out ∧
  Half N L a (Series.opposite v.key.offset) x y.neg v.left ∧
  Half N L a v.key.offset x y v.right ∧
  (∀ side, Fr (122*L) (g side).out) ∧ Fr (56*L) (Interp.exactZ c v.term).out ∧
  Fr (packetW orders L) (Interp.packet orders id N s d a (Words.rowBits N) c p
    (Interp.prepare orders N a) z v).out

theorem packet (hn : 2^32 ≤ N) (h : Data N L) (hs : s < grid N) (hz : GoodRow N z)
    (hu : 0 < z.step) (hd : d = 1 ∨ d = 2) (ha : a ≤ 61*L) (hc : c ≤ 2*L) (p : Bool) :
    Packet N L s d a c p z
      (Center.fetch (tables N c).kernel N s (denominator N) z p d (CyclicRow.build N d)).data := by
  let key := Series.request N s (denominator N) z
  have hk : key.atTerm ≤ z.last := min_le_left _ _
  have hl := h.room
  have ht : 0 < (N.sqrt:ℤ) := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
  have he : Scalar (4*L) (N.sqrt:ℤ) := smallNat (h.root.enlarge (by omega))
  have hx : Fr (4*L) (Interp.weight N p (Line.index z key.atTerm)).out := by
    rw [Interp.weight]; split
    · exact ⟨smallNat ((rowPos hz hk).1.trans (h.idx.enlarge (j:=4*L) (by omega))),zero _,he,ht⟩
    · exact intFr (one _)
  have hy : Fr (4*L) (Interp.slopeZ N p z).out := by
    rw [Interp.slopeZ]; split
    · exact ⟨smallNat (hz.2.1.trans (h.root.enlarge (by omega))),zero _,he,ht⟩
    · exact intFr (zero _)
  obtain ⟨hf,hr,hi,hv⟩ := position h hs hz hu
  have h1 := half (u:=Interp.weight N p (Line.index z key.atTerm)) (v:=(Interp.slopeZ N p z).neg)
    h ha hv.neg hx hy.neg hd key.left
  have h2 := half (u:=Interp.weight N p (Line.index z key.atTerm)) (v:=Interp.slopeZ N p z)
    h ha hv hx hy hd key.right
  have hg := reciprocal h hs hz hu hd ha
  have hw := h.division ((magnitude (seeds h hd c)).enlarge (by omega))
  have hb := termBound hs hz hk p d (Center.prepare N (denominator N) c)
  have hm := fromMag (L:=56*L) (hb.trans ((hw.plus hw).enlarge (by omega)))
  have ht' := dyadic (b:=c) hm (by omega)
  simp only [tables,Center.fetchEq,Center.run,Series.pairEq]
  refine ⟨hf,hr,hi,hv,hx,hy,h1,h2,hg,ht',?_⟩
  exact ((((hg true).mul h1.2.2).add ht').add ((hg false).mul h2.2.2)).up
    (by unfold packetW; omega)
