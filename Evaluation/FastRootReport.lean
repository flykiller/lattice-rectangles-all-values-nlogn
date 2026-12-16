import FastRootAnswers
import FastRootCost
namespace Rectangles.Analysis.Digits.Fast.RootBank
open Line Line.Fixed Safe Far Level Single
open Nodal (orders)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W : ℕ} {w p : Bool}
open Tensor (Cap)
open CyclicRow.Width (VectorFits Small)
open Rectangles.Paper (Word Runs State)
open CyclicRow.Ram (PerformsProduct productRuns roundBlock roundBlockSpec Holds output program decoded phaseProgram inputs)

open TransferWidth (Routed)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources NodeEval.nodes
  Catalogue.makeLine RegData.vector LeafBank.material Level.build

theorem prepared (N : ℕ) (w p : Bool) :
    let a := Direct.select (RootBank.prepare N) w p
    let x := Direct.select (NodeEval.prepare N) w p
    a.points.rotations = table (denominator N) (prec N) ∧
    a.N = x.N ∧ a.q = x.q ∧ a.n = x.n ∧ a.j = x.j ∧
      a.leafBits = x.leafBits ∧ a.tree = x.tree := by
  have he : Direct.select (RootBank.prepare N) w p = RootBank.setup N w p := by
    cases w <;> cases p <;> rfl
  rw [he,NodeEval.prepare,Direct.selectEq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem routed {L s l r : ℕ} (N : ℕ) (w p : Bool)
    (h : Routed N L s l r p (Direct.select (NodeEval.prepare N) w p)) :
    Routed N L s l r p (Direct.select (RootBank.prepare N) w p) := by
  obtain ⟨_,hN,hq,hn,hj,hb,ht⟩ := prepared N w p
  unfold Routed
  rw [hN,hq,hn,hj,hb,ht]
  exact h

theorem wide {L A : ℕ} (h : TransferWidth.Fits N W (TransferWidth.budget orders L))
    (hl : L = TransferWidth.slope A*precision N) : 8192*precision N ≤ W := by
  have hf : 8192 ≤ WidthProof.factor := by
    unfold WidthProof.factor
    iterate 7 apply le_trans _ (Nat.le_add_right _ _)
    exact (by decide : 8192 ≤ 10000)
  have hh : 8192 ≤ TransferWidth.slope A :=
    (hf.trans (Nat.le_add_right _ A)).trans (Nat.le_add_right _ _)
  have ht := Nat.mul_le_mul_right (precision N) hh
  rw [← hl] at ht
  exact ht.trans (((Nat.le_mul_of_pos_left L (by decide : 0 < 200)).trans
    (Nat.le_add_right _ (TransferWidth.leafCost orders L))).trans
      (((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_add_right _ 2)).trans h.1))

def Correct (N : ℕ) :=
  ∀ s l r : ℕ, s < grid N → 1 ≤ l → r ≤ N.sqrt → ∀ w p : Bool,
    let a := Direct.query (RootBank.prepare N) s l r w p
    0 < a.den ∧ (l > r → Series.val a = 0) ∧
    ‖Series.val a - Rectangles.Paper.T06.sum N s l r w p‖^8 *
      (N:ℝ)^(if w then 19 else 23 : ℕ) ≤ 1

theorem uniform :
    ∃ M code A B C, 0 < A ∧ CyclicRow.Ram.Tape.Gen.Sim orders code A B C ∧
    ∀ N, 2^32 ≤ N →
      let P := precision N
      let W := A*P
      let L := TransferWidth.slope M*P
      TransferWidth.Verified orders N C L W ∧ TransferWidth.Charges N (TransferWidth.slope M) A P ∧
      Correct N ∧ Seeds N W ∧
      (∀ w p, (Direct.select (RootBank.prepare N) w p).points.rotations =
        table (denominator N) (prec N)) ∧
      (∀ s l r, s < grid N → r ≤ N.sqrt → ∀ w p,
        Routed N L s l r p (Direct.select (RootBank.prepare N) w p)) ∧
      4*steps N W ≤ charge A*N*P ∧
      4*steps N W*(6*W) ≤ (6*A*charge A)*N*P^2 := by
  obtain ⟨M,code,A,B,C,hA,hp,hv⟩ := TransferWidth.uniform
  refine ⟨M,code,A,B,C,hA,hp,?_⟩
  intro N hn P W L
  obtain ⟨hs,hc⟩ := hv N hn
  have hw : 8192*precision N ≤ W := wide (A:=M) (hs.2.2.2.2.1 _ le_rfl) rfl
  exact ⟨hs,hc,answers hn,seeds hn hw,fun w p => (prepared N w p).1,
    fun s l r h1 h2 w p => routed N w p (hs.2.2.2.2.2.2 s l r h1 h2 w p),total hn A⟩
