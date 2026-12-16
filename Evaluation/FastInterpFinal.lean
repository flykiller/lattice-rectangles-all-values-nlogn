import FastInterpReplay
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

open RadialNode (Correct Installed cost)
attribute [local irreducible] TransferWidth.budget WidthProof.factor TransferWidth.slope RadialNode.prepare
def Replayed (N W L : ℕ) :=
  ∀ (a : ℕ), a ≤ 61*L → ∀ (x : Fraction), Fr (27*L) x →
  ∀ d, d = 1 ∨ d = 2 → ∀ (p : Bool) (t : Series.Address),
  let T := CyclicRow.build N d
  let v := Series.fetch (if p then T.weighted else T.plain) t
  let A := Interp.table orders (Interp.roots orders a)
  let b := Words.rowBits N
  let r := replay a b (Interp.normalized N x) A v
  r.1 = (Interp.column orders id N a b (Interp.roots orders a) x v).out ∧
  (∀ op ∈ r.2, CyclicRow.Ram.PerformsProduct N W op.1 op.2) ∧
  r.2.length ≤ upper orders ∧
  r.2.length*(10*W+3) ≤ upper orders*(10*W+3) ∧
  r.2.length*(6*W*(10*W+3)) ≤ upper orders*(6*W*(10*W+3))

theorem replayed {W : ℕ} (hm : Machine N W L) : Replayed N W L := by
  intro a ha x hx d hd p t T v A b r
  have hh : 0 < (Interp.normalized N x).den := mul_pos hx.pos (by positivity)
  have hc : Interp.canonical x = x := by
    rw [Interp.canonical,ite_eq_right hx.pos.ne',ite_eq_right (not_lt.mpr hx.pos.le)]
  unfold r
  rw [replayEq a b hh]
  refine ⟨?_,hm a ha x hx d hd p t⟩
  simp only [Interp.column,Interp.applyZ,hc,id_eq]
  rfl

theorem uniform :
    ∃ M code A B C, 0 < A ∧ CyclicRow.Ram.Tape.Gen.Sim orders code A B C ∧
    ∀ N, 2^32 ≤ N →
      let P := precision N
      let W := A*P
      let L := TransferWidth.slope M*P
      let D := 2*(RootBank.charge A + Radial.factor A)
      WithRadialTable.Rectangles.Analysis.Digits.Fast.TransferWidth.Verified orders N C L W ∧ TransferWidth.Charges N (TransferWidth.slope M) A P ∧
      Correct N ∧ Installed N W ∧ RootBank.Seeds N W ∧
      (∀ w p, Radial.Column N W (Direct.select (RadialNode.prepare N) w p).points) ∧
      (∀ s l r, s < grid N → r ≤ N.sqrt → ∀ w p,
        Routed N L s l r p (Direct.select (RadialNode.prepare N) w p)) ∧
      (∀ e ≤ 8*(256*P+3)+35, TransferWidth.Fits N W e) ∧
      packetW orders L ≤ TransferWidth.budget orders L ∧ Replayed N W L ∧
      (∀ s l r, s < grid N → r ≤ N.sqrt → ∀ w p,
        Checked L s l r (Direct.select (RadialNode.prepare N) w p)) ∧
      cost N W ≤ D*N*P ∧ cost N W*(6*W) ≤ (6*A*D)*N*P^2 := by
  obtain ⟨M,code,A,B,C,hA,hp,hv⟩ :=
    RadialNode.uniform
  refine ⟨M,code,A,B,C,hA,hp,?_⟩
  intro N hn P W L D
  obtain ⟨hs,hc,ha,hi,hz,hr,ht,he,hb,hb2⟩ := hv N hn
  have hf : WidthProof.factor*precision N ≤ L := by
    apply Nat.mul_le_mul_right
    unfold TransferWidth.slope
    omega
  have hh : TransferWidth.Bounds N L := hs.2.2.2.1
  have hd := data hn hh.toSize hf
  have hw := room hd.room
  exact ⟨hs,hc,ha,hi,hz,hr,ht,he,hw,replayed (machine hd (hs.2.2.2.2.1 _ hw)),
    fun _ _ _ hk hu w p => selected hn hd hk hu _ w p,hb,hb2⟩
