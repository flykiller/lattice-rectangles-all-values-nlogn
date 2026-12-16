import FastInterpRoute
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
attribute [local irreducible] CyclicRow.build

attribute [local irreducible] RadialNode.nodes Level.readInterval CyclicRow.tables
  LeafPath.computedTree Radial.build Interp.prepare Regular.build Fields.build

def Checked (L s l r : ℕ) (S : Online.Ready) :=
  let v := (sampleInterval S.N s S.q S.n S.p S.tree S.rows l r).data
  let y := Interp.runWith S.n S.castIdx S.N s S.a S.rowBits (S.c+1) S.p S.rotations v
  S.a ≤ 61*L ∧ S.n = orders ∧ S.rowBits ≤ L ∧
  SideOK S.N L s S.a (S.c+1) S.p v.1 ∧ SideOK S.N L s S.a (S.c+1) S.p v.2 ∧
  EndOK S.n L y.1 ∧ EndOK S.n L y.2

noncomputable def standardState (N b c : ℕ) (R : ReadZ) (w p : Bool) :=
  Radial.loadTables Radial.build orders Build.Q N c (coeffBits N+2) (Words.rowBits N)
    (keepBits N) (Regular.sampleBits N) (Words.boxBits N) id w p
    (LeafPath.computedTree N b R w p) (tables N (c+1)) (RegData.vector N w)

theorem agree (m n q : ℕ) (hm : m = matrixBits) (hn : n = orders) (hq : q = Build.Q)
    (N b c : ℕ) (R : ReadZ) (w p : Bool) :
    Radial.setupAt Radial.build m n q N b c (Fin.cast hn) R w p (LeafBank.material N w)
      (RegData.vector N w) = standardState N b c R w p := by
  subst m n q
  simp only [Radial.setupAt,Direction.computedEq,Catalogue.makeLineEq,Catalogue.widthEq,
    Catalogue.rowWidthEq,Catalogue.sampleWidthEq]
  unfold standardState tables LeafPath.computedTree
  rfl

theorem stateEq (N : ℕ) (w p : Bool) :
    Direct.select (RadialNode.prepare N) w p =
      standardState N (Direct.bits N) (coeffBits N+7) (RadialNode.nodes N) w p := by
  have he : Direct.select (RadialNode.prepare N) w p = RadialNode.setup Radial.build N w p := by
    cases w <;> cases p <;> rfl
  rw [he]
  have hq : 6*(Nodal.stepsFor (Catalogue.bitsQ Catalogue.columns)+1) = Build.Q := by rw [Catalogue.bitsEq]
  exact agree _ _ _ Catalogue.bitsEq Catalogue.orderEq hq N _ _ _ w p

theorem selected (hn : 2^32 ≤ N) (h : Data N L) (hs : s < grid N) (hr : r ≤ N.sqrt)
    (l : ℕ) (w p : Bool) :
    Checked L s l r (Direct.select (RadialNode.prepare N) w p) := by
  rw [stateEq]
  let R := RadialNode.nodes N
  let b := Direct.bits N
  let c := coeffBits N+7+1
  let a := digits N c
  let v := (readInterval N s Build.Q orders (LeafPath.computedTree N b R w p) l r).data
  have hj : orderedJobs N s r v.1 ∧ orderedJobs N s (l-1) v.2 := by
    unfold v
    rw [LeafPath.readEq]
    exact LeafPath.intervalRange hn hs l r hr b w p R
  have hp : orderly N s r v.1 ∧ orderly N s (l-1) v.2 := by
    unfold v
    rw [LeafPath.readEq]
    exact LeafPath.intervalProper hn hs l r hr b w p R
  have hc : c ≤ 2*L := by have := h.room; have := h.bits; unfold c; omega
  have ha : a ≤ 61*L := digitsBound h hc
  have h1 := inputOK hn h hs ha hc p hj.1 hp.1
  have h2 := inputOK hn h hs ha hc p hj.2 hp.2
  have hb : Words.rowBits N ≤ L := by have hx := h.row; unfold Words.rowSigned at hx; omega
  simp only [Checked,standardState,Radial.loadTables,sampleInterval,Interp.runWith]
  exact ⟨ha,True.intro,hb,h1,h2,outputOK h1,outputOK h2⟩
