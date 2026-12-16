import FastBrushPair

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Feed
open Chunk
variable {I B : α → ℕ} {ord : Bool}

def weight (N i r : ℕ) :=
  (pass N i false).getD r 0 * (pass N i true).getD (Chunk.nodeCount N-1-r) 0

def offset (N : ℕ) (ord : Bool) (i r : ℕ) := times (input N ord i) (weight N i r,0)

theorem weightEq (N i : ℕ) {r : ℕ} (hr : r < Chunk.nodeCount N) :
    weight N i r = TwoPass.atIndex (bitsIn N) (wideWidth N) (pair N i) (Chunk.shift N r) := by
  have ha : (Chunk.shift N r+wideWidth N-1).toNat = r := by
    rw [Chunk.shift,widthEq];omega
  have hb : ((wideWidth N:ℤ)-Chunk.shift N r).toNat = Chunk.nodeCount N-1-r := by
    rw [Chunk.shift,Chunk.nodeCount,widthEq];omega
  have h₁ : r < (pass N i false).size := by rw [size]; exact hr
  have h₂ : Chunk.nodeCount N-1-r < (pass N i true).size := by rw [size]; omega
  rw [TwoPass.atIndex,ha,hb]
  simp only [pair,weight,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem h₁,
    Array.getElem?_eq_getElem h₂,Option.getD_some]

theorem offsetEq (N i : ℕ) (ord : Bool) {r : ℕ} (hr : r < Chunk.nodeCount N) (j : ℕ) :
    (if target N i r = j then offset N ord i r else 0) = addend N ord i r j := by
  rw [← agree,TwoPass.termAt,offset,weightEq _ _ hr,same N i ord]
  rfl

theorem weightRead (h : Cook.Inputs W) (u : Packed W code (fun x ↦ pair (W.N x) (I x)))
    (hr : Num W.env B) (hl : ∀ x, B x < Chunk.nodeCount (W.N x)) :
    Z W.env (fun x ↦ weight (W.N x) (I x) (B x)) := by
  have ha : ∀ x, B x < (pass (W.N x) (I x) false).size := fun x ↦ by
    rw [size];exact hl x
  have hb : ∀ x, Chunk.nodeCount (W.N x)-1-B x < (pass (W.N x) (I x) true).size := fun x ↦ by
    rw [size];have := hl x;omega
  have a : Z W.env (fun x ↦ (pass (W.N x) (I x) false).getD (B x) 0) :=
    (Packed.getD u.split.1 hr ha 0).view
  have b : Z W.env (fun x ↦ (pass (W.N x) (I x) true).getD
      (Chunk.nodeCount (W.N x)-1-B x) 0) :=
    (Packed.getD u.split.2 (((Numbers.nodes h).sub (Num.const 1)).sub hr) hb 0).view
  exact a.mul b

theorem offsetRead (h : Cook.Inputs W) (data : Ledger.Supplied W) (hi : Num W.env I)
    (u : Packed W code (fun x ↦ pair (W.N x) (I x))) (hr : Num W.env B)
    (hl : ∀ x, B x < Chunk.nodeCount (W.N x)) (ord : Bool) :
    V W.env (fun x ↦ offset (W.N x) ord (I x) (B x)) :=
  (read h data hi ord).mul (v:=fun x ↦ (weight (W.N x) (I x) (B x),0))
    ⟨weightRead h u hr hl,Z.const 0⟩

end Feed
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
