import FastInterpOps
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

open CyclicRow.Ram (PerformsProduct)

theorem room (hl : 32 ≤ L) : packetW orders L ≤ TransferWidth.budget orders L := by
  have hn : 109 ≤ orders := by unfold Nodal.orders Nodal.steps Nodal.stepsFor; omega
  have aux (n : ℕ) (hn : 109 ≤ n) : packetW n L ≤ TransferWidth.budget n L := by
    have h1 := Nat.mul_le_mul_right L hn
    have h2 := Nat.mul_le_mul_right (n*L) hn
    have h3 := Nat.mul_le_mul_right (n*n*L) hn
    have h4 := Nat.mul_le_mul_right n hl
    unfold packetW halfW colW InterpWidth.width TransferWidth.budget leafCost mixCost
    nlinarith only [hl,h1,h2,h3,h4,Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n*n*n)]
  exact aux orders hn

def Machine (N W L : ℕ) :=
  ∀ (a : ℕ), a ≤ 61*L → ∀ (x : Fraction), Fr (27*L) x →
  ∀ d, d = 1 ∨ d = 2 → ∀ (p : Bool) (t : Series.Address),
  let T := CyclicRow.build N d
  let v := Series.fetch (if p then T.weighted else T.plain) t
  let A := Interp.table orders (Interp.roots orders a)
  let b := Words.rowBits N
  let u := Interp.normalized N x
  let ops := operations a b u A v
  (∀ op ∈ ops, PerformsProduct N W op.1 op.2) ∧
  ops.length ≤ upper orders ∧
  ops.length*(10*W+3) ≤ upper orders*(10*W+3) ∧
  ops.length*(6*W*(10*W+3)) ≤ upper orders*(6*W*(10*W+3))

theorem machine {W : ℕ} (h : Data N L) (hw : TransferWidth.Fits N W (packetW orders L)) :
    Machine N W L := by
  intro a ha x hx d hd p t T v A b u ops
  have hl := h.room
  have hb : b ≤ L := by have hh := h.row; unfold Words.rowSigned at hh; unfold b; omega
  have hv : Cap (Interp.charge orders (v ∘ id)) (4*L) :=
    (fetchCap orders id _ t).trans (stored h hd p)
  have he := (col h ha hx hv).2.1
  have ho : SafeOps (colW orders L) ops :=
    operationsFit (L:=7*(27*L)) (h.orderCap.enlarge (by omega)) (by omega) (by omega)
      (fun j i => widen (roots a j i) (by omega))
      (fun i => widen (samples hv i) (by omega)) he
  have hk : ops.length ≤ upper orders := count a b u A v
  refine ⟨?_,hk,Nat.mul_le_mul_right _ hk,Nat.mul_le_mul_right _ hk⟩
  intro op hop
  have hh : colW orders L ≤ packetW orders L := by unfold packetW halfW; omega
  exact hw.2.1 _ _ ((ho op hop).1.up hh) ((ho op hop).2.up hh)
