import FastBrushPortion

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
namespace Portion
open Chunk
variable {b : ℕ} {ord : Bool} {I B J : α → ℕ}

open Canopy

def place (N b i : ℕ) :=
  Feed.target N (start N b (i/Chunk.nodeCount N)) (i%Chunk.nodeCount N)

def item (N b : ℕ) (ord : Bool) (i : ℕ) :=
  Feed.offset N ord (start N b (i/Chunk.nodeCount N)) (i%Chunk.nodeCount N)

def increment (N b : ℕ) (ord : Bool) (j : ℕ) :=
  VectorBins.value (entries N) (place N b) (item N b ord) j

def sums (N b : ℕ) (ord : Bool) :=
  VectorBins.output (MainFFT.len N) (entries N) (place N b) (item N b ord)

theorem destination (N b i : ℕ) : place N b i < MainFFT.len N := Feed.targetLt ..

theorem next (N b : ℕ) (ord : Bool) (j : ℕ) :
    stage N ord (b+1) j = stage N ord b j + increment N b ord j := by
  rw [Chunk.batch,increment,VectorBins.value]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  exact (Feed.offsetEq _ _ _ (Nat.mod_lt _ (nodesPos N)) j).symm

theorem atIndex (h : Cook.Inputs W) (data : Ledger.Supplied W) (hb : Num W.env B)
    (u : Packed W table (fun x ↦ blocks (W.N x) (B x))) (hi : Num W.env I)
    (hl : ∀ x, I x < entries (W.N x)) (ord : Bool) :
    Num W.env (fun x ↦ place (W.N x) (B x) (I x)) ∧
    V W.env (fun x ↦ item (W.N x) (B x) ord (I x)) := by
  have hn := Numbers.nodes h
  have hz := hi.div hn
  have hr := hi.mod hn
  have hh (x : α) : I x / Chunk.nodeCount (W.N x) < Chunk.length (W.N x) :=
    (Nat.div_lt_iff_lt_mul (nodesPos _)).mpr (hl x)
  have he := beginAt h hb hz
  exact ⟨Feed.address h data he hr,Feed.offsetRead h data he (fetch u hz hh) hr
    (fun _ ↦ Nat.mod_lt _ (nodesPos _)) ord⟩

theorem gather (h : Cook.Inputs W) (data : Ledger.Supplied W) (hb : Num W.env B)
    (u : Packed W table (fun x ↦ blocks (W.N x) (B x))) (ord dir : Bool) :
    Bins.Inputs W (fun x ↦ MainFFT.len (W.N x)) (fun x ↦ entries (W.N x))
      (fun x ↦ place (W.N x) (B x)) (fun x i ↦ Canopy.part dir (item (W.N x) (B x) ord i)) := by
  refine ⟨Numbers.len h,Numbers.rows h,fun _ _ _ ↦ destination ..,?_⟩
  intro β U q i v hi hl
  have ha : Packed U table (fun y ↦ blocks (U.N y) (B (q y))) :=
    (u.extend v).eq (fun y ↦ by rw [v.size])
  have he := atIndex (h.extend v) (data.extend v) (v.number hb) ha hi
    (fun y ↦ by rw [v.size];exact hl y) ord
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at he
  refine ⟨he.1,?_⟩
  cases dir
  · exact he.2.re
  · exact he.2.im

theorem sum (h : Cook.Inputs W) (data : Ledger.Supplied W) (hb : Num W.env B)
    (u : Packed W table (fun x ↦ blocks (W.N x) (B x))) (ord : Bool) :
    Issued W (fun x ↦ VectorBins.code.pack (sums (W.N x) (B x) ord))
      (fun x ↦ VectorBins.time (MainFFT.len (W.N x)) (entries (W.N x))) :=
  VectorBins.run (f:=fun x ↦ item (W.N x) (B x) ord)
    (gather h data hb u ord false) (gather h data hb u ord true)

end Portion
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
