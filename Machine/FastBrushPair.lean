import FastBrushStream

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

def pair (N i : ℕ) := (pass N i false, pass N i true)
def code := Bins.code.pair Bins.code
def time (N : ℕ) := (5*Chunk.nodeCount N+1)+(5*Chunk.nodeCount N+1)+1

theorem measure : Measured code := Measured.pair Bins.measure _

theorem width (N i : ℕ) (dir : Bool) :
    (Bins.code.pack (pass N i dir)).length = Chunk.nodeCount N + Chunk.nodeCount N + 1 := by
  change (Codec.signed.arrayWords _).length = _
  rw [FixedWidth.signed.length,size,Nat.mul_one]

theorem words (N i : ℕ) : (code.pack (pair N i)).length = 4*Chunk.nodeCount N+3 := by
  rw [code,pair,Codec.pairLength,width,width]
  omega

theorem step (N i : ℕ) (dir : Bool) (hj : j+1 < Chunk.nodeCount N) :
    TwoPass.advance (seed N i dir) (degree N i) j ((pass N i dir).getD j 0) =
      (pass N i dir).getD (j+1) 0 := by
  rw [get N i dir (Nat.lt_of_succ_lt hj),get N i dir hj,TwoPass.digitsAt]

theorem issue (h : Cook.Inputs W) (data : Ledger.Supplied W) (hi : Num W.env I) (dir : Bool) :
    Issued W (fun x ↦ Bins.code.pack (pass (W.N x) (I x) dir))
      (fun x ↦ 5*Chunk.nodeCount (W.N x)+1) := by
  refine Stream.emit (A:=fun x ↦ pass (W.N x) (I x) dir) (k:=617)
    (Numbers.nodes h) (fun x ↦ size ..) (fun _ hx _ hl ↦ bounded hx _ dir hl) ?_ ?_
  · refine (Numbers.input h).unit.val.eq ?_
    intro x
    rw [get _ _ _ (nodesPos _),TwoPass.digitsAt]
  · intro β U q j v hj hl g
    exact (Stream.advance (v.scalar (remainder h data hi dir))
      (v.scalar (Numbers.modulus h hi).val) hj g).eq (fun y ↦ step _ _ dir (hl y))

theorem run (h : Cook.Inputs W) (data : Ledger.Supplied W) (hi : Num W.env I) :
    Issued W (fun x ↦ code.pack (pair (W.N x) (I x))) (fun x ↦ time (W.N x)) :=
  Issued.pair Bins.measure (issue h data hi false) (issue h data hi true)

theorem same (N i : ℕ) (ord : Bool) : pair N i =
    TwoPass.buildPair (bitsIn N) (wideWidth N)
      ((packet N ord i).a % (packet N ord i).d) (packet N ord i).d := by
  simp only [pair,passEq,Chunk.nodeCount,seed,packet,widthEq,TwoPass.buildPair]
  rfl

end Feed
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
