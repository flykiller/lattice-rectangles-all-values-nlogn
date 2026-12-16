import FastTransferPrefix
namespace Rectangles.Analysis.Digits.Fast.TransferWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits RoundRaw powSmall vector rounding)
open Tensor (Cap)
open WidthProof (factor nodeWidth)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ factor Direct.sources NodeEval.nodes
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool} {C : ChildZ}
open Series (Fraction)
open Nodal (orders)
attribute [local irreducible] Transfer.line Catalogue.makeLine LeafBank.material

attribute [local irreducible] Level.build Level.slice Level.access Level.leaf Level.reduce
  Level.emitPart Parts.far Parts.leaf levelsAt RegData.vector Level.readInterval

def Routed (N L s l r : ℕ) (p : Bool) (a : Online.Ready) :=
  let v := (Level.readInterval a.N s a.q a.n a.tree l r).data
  BundleOK a.N L s r a.n a.j a.leafBits p v.1 ∧
  BundleOK a.N L s (l-1) a.n a.j a.leafBits p v.2 ∧ a.N = N

theorem routeGiven (hn : 2^32 ≤ N) (hs : Bounds N L) (hx : s < grid N) (hr : r ≤ N.sqrt)
    (w p : Bool) (l : ℕ) (a : Online.Ready)
    (ha : a.N = N ∧ a.n = orders ∧ a.j = coeffBits N+2 ∧ a.leafBits = keepBits N ∧
      a.tree.layers = levelsAt N w p ∧ a.tree.tails = LeafBank.material N w) :
    Routed N L s l r p a := by
  unfold Routed
  rw [ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1]
  have h := interval hn hs hx hr w p l a.q a.tree ha.2.2.2.2.1 ha.2.2.2.2.2
  exact ⟨h.1,h.2,rfl⟩

theorem assembledFields (m n q : ℕ) (hm : m = matrixBits) (hn : n = orders)
    (h : Fin n → Fin orders) (N : ℕ) (w p : Bool) :
    let a := Online.assemble m n q N (Direct.bits N) (coeffBits N+7) h
      (NodeEval.nodes N) w p (LeafBank.material N w) (RegData.vector N w)
    a.N = N ∧ a.n = orders ∧ a.j = coeffBits N+2 ∧ a.leafBits = keepBits N ∧
      a.tree.layers = levelsAt N w p ∧ a.tree.tails = LeafBank.material N w := by
  intro a
  unfold levelsAt
  refine ⟨rfl,hn,rfl,?_,rfl,rfl⟩
  change Catalogue.leafWidth m n N = keepBits N
  rw [hn,hm]
  rfl

theorem selected (hn : 2^32 ≤ N) (hs : Bounds N L) (hx : s < grid N) (hr : r ≤ N.sqrt)
    (w p : Bool) (l : ℕ) :
    Routed N L s l r p (Direct.select (NodeEval.prepare N) w p) := by
  let a := Direct.select (NodeEval.prepare N) w p
  have ha : a.N = N ∧ a.n = orders ∧ a.j = coeffBits N+2 ∧ a.leafBits = keepBits N ∧
      a.tree.layers = levelsAt N w p ∧ a.tree.tails = LeafBank.material N w := by
    unfold a
    rw [NodeEval.prepare,Direct.selectEq]
    let m := Catalogue.bitsQ Catalogue.columns
    exact assembledFields _ _ (6*(Nodal.stepsFor m+1)) Catalogue.bitsEq Catalogue.orderEq
      Catalogue.orderIndex N w p
  exact routeGiven hn hs hx hr w p l a ha
