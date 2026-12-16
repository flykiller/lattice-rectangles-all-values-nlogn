import FastBrushScatter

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

def buffers := table.pair (VectorBins.code.pair VectorBins.code)
def cache (N b : ℕ) := (blocks N b, sums N b false, sums N b true)
def ticks (N : ℕ) :=
  let v := VectorBins.time (MainFFT.len N) (entries N)
  time N + (v+v+1) + 1
def capacity (N : ℕ) := 425*N

theorem measureBuffers : Measured buffers :=
  Measured.pair (Measured.pair VectorBins.measure _) _

theorem fits (hn : 2^32 ≤ N) (b : ℕ) : (buffers.pack (cache N b)).length ≤ capacity N := by
  rw [cache,buffers,Codec.pairLength,Codec.pairLength,sums,sums,
    VectorBins.words,VectorBins.words,capacity]
  dsimp only
  have := space (by omega : 2 ≤ N) b
  have := Cook.Phases.mainSize _ hn
  omega

theorem ticksBound (hn : 2^32 ≤ N) : ticks N ≤ 2010*N := by
  have := cost (by omega : 2 ≤ N)
  have := Cook.Phases.mainSize _ hn
  have := entriesBound (by omega : 2 ≤ N)
  simp only [ticks,VectorBins.cost]
  omega

theorem produce (h : Cook.Inputs W) (data : Ledger.Supplied W) (hb : Num W.env B) :
    Issued W (fun x ↦ buffers.pack (cache (W.N x) (B x))) (fun x ↦ ticks (W.N x)) := by
  let V := fun N ↦ VectorBins.time (MainFFT.len N) (entries N)
  refine Issued.next (F:=table) (f:=fun x ↦ blocks (W.N x) (B x))
    (ys:=fun x ↦ (VectorBins.code.pair VectorBins.code).pack
      (sums (W.N x) (B x) false,sums (W.N x) (B x) true))
    (r:=fun x ↦ V (W.N x)+V (W.N x)+1) (issue h data hb) measure ?_
  intro β U q v z
  have ht := z.eq (b:=fun y ↦ blocks (U.N y) (B (q y))) (fun y ↦ by rw [v.size])
  have hg (ord : Bool) := sum (h.extend v) (data.extend v) (v.number hb) ht ord
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at hg
  exact Issued.pair VectorBins.measure (hg false) (hg true)

theorem read (u : Packed W buffers (fun x ↦ cache (W.N x) (B x)))
    (hj : Num W.env J) (hl : ∀ x, J x < MainFFT.len (W.N x)) (ord : Bool) :
    V W.env (fun x ↦ increment (W.N x) (B x) ord (J x)) := by
  refine VectorBins.read (p:=fun x ↦ MainFFT.len (W.N x)) (n:=fun x ↦ entries (W.N x))
    (A:=fun x ↦ place (W.N x) (B x)) (f:=fun x ↦ item (W.N x) (B x) ord) ?_ hj hl
  cases ord
  · exact u.split.2.split.1
  · exact u.split.2.split.2

end Portion
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
