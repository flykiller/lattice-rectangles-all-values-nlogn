import FastBrushBounds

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
namespace Roll
open Chunk Canopy
open Line.ZTransform (load)
variable {b : ℕ} {ord : Bool} {I B J : α → ℕ}

def time (N : ℕ) := 4*MainFFT.len N+1
def cost (N : ℕ) := time N+time N+1
def ticks (N : ℕ) := Temp.price (Portion.capacity N) (Portion.ticks N) (cost N)
def initial (N : ℕ) := 4*(Portion.capacity N+1)+1+cost N+1

theorem beginColumn (h : Cook.Inputs W) (ord : Bool) :
    Issued W (fun x ↦ Codec.vecList.pack (column (W.N x) 0 ord)) (fun x ↦ time (W.N x)) := by
  refine Column.write (A:=fun x ↦ column (W.N x) 0 ord) (Numbers.len h)
    (fun _ ↦ columnSize ..) ?_
  intro β U q i v hi hl
  exact (V.const 0).eq (fun y ↦ by rw [value _ _ _ (hl y),Chunk.initial])

theorem start (h : Cook.Inputs W) :
    Writer W (fun x ↦ code.pack (page (W.N x) 0)) (fun x ↦ initial (W.N x)) := by
  have hw := Issued.pair vectorMeasure (beginColumn h false) (beginColumn h true)
  exact Temp.start (available h) (hw.writer ((cells h).eq (fun x ↦ (words _ 0).symm)))

theorem add (h : Cook.Inputs W) (u : Packed W code (fun x ↦ page (W.N x) (B x)))
    (d : Packed W Portion.buffers (fun x ↦ Portion.cache (W.N x) (B x))) (ord : Bool) :
    Issued W (fun x ↦ Codec.vecList.pack (column (W.N x) (B x+1) ord))
      (fun x ↦ time (W.N x)) := by
  refine Column.write (A:=fun x ↦ column (W.N x) (B x+1) ord) (Numbers.len h)
    (fun _ ↦ columnSize ..) ?_
  intro β U q i v hi hl
  have hu := (u.extend v).eq (b:=fun y ↦ page (U.N y) (B (q y))) (fun y ↦ by rw [v.size])
  have hd := (d.extend v).eq (b:=fun y ↦ Portion.cache (U.N y) (B (q y))) (fun y ↦ by rw [v.size])
  have hg (y : β) : i y < MainFFT.len (U.N y) := by rw [v.size];exact hl y
  refine ((read hu hi hg ord).add (Portion.read hd hi hg ord)).eq ?_
  intro y
  rw [value _ _ _ (hl y),v.size,Portion.next]

theorem move (h : Cook.Inputs W) (data : Ledger.Supplied W) (hb : Num W.env B)
    (u : Packed W code (fun x ↦ page (W.N x) (B x))) :
    Issued W (fun x ↦ code.pack (page (W.N x) (B x+1))) (fun x ↦ ticks (W.N x)) := by
  refine Temp.localize (F:=Portion.buffers) (f:=fun x ↦ Portion.cache (W.N x) (B x))
    (ys:=fun x ↦ pairCode.pack (both (W.N x) (B x+1))) (r:=fun x ↦ cost (W.N x))
    (available h) (fun x ↦ Portion.fits (h.large x) _) ((cells h).eq (fun _ ↦ (words ..).symm))
    (Portion.produce h data hb) Portion.measureBuffers ?_
  intro β U q v d
  have hu := (u.extend v).eq (b:=fun y ↦ page (U.N y) (B (q y))) (fun y ↦ by rw [v.size])
  have hd := d.eq (b:=fun y ↦ Portion.cache (U.N y) (B (q y))) (fun y ↦ by rw [v.size])
  have he (ord : Bool) := add (h.extend v) hu hd ord
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at he
  exact Issued.pair vectorMeasure (he false) (he true)

end Roll
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
