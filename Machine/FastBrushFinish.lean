import FastBrushRun
import FastExactFFT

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

attribute [local irreducible] Exact.input Signal.tables

theorem same (N : ℕ) (ord : Bool) :
    Exact.pole N ord = (Transfer.column N (Exact.row N ord)).data := by
  cases ord <;> simp only [Exact.pole,Exact.columns,Fast.setup,TwoPass.prepare,Exact.row,
    Bool.false_eq_true,ite_true,ite_false,Fast.scatterEq]

theorem poleSize (N : ℕ) (ord : Bool) : (Exact.pole N ord).size = MainFFT.len N := by
  rw [same,Transfer.column,TwoPass.finish]
  exact Array.size_ofFn

theorem poleRead (hn : 2 ≤ N) (ord : Bool) (hj : j < MainFFT.len N) :
    load (Exact.pole N ord) j =
      Line.ZTransform.shrink (2^(TwoPass.guard N+(bitsIn N+bitsIn N))) (stage N ord (rounds N) j) := by
  rw [same,Chunk.final hn ord hj,Transfer.column,TwoPass.finish]
  simp only [load,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hj,Option.getD_some]

theorem result (h : Cook.Inputs W) (u : Tapes.Present W archive)
    (hj : Num W.env J) (hl : ∀ x, J x < MainFFT.len (W.N x)) (ord : Bool) :
    V W.env (fun x ↦ load (Exact.pole (W.N x) ord) (J x)) := by
  have hv := read (last u) hj hl ord
  have hp := Numbers.input h
  have hs := (Numbers.round h).add (hp.add hp)
  exact (hv.shrink hs.unit.val).eq (fun x ↦
    (poleRead (by have := h.large x;omega) ord (hl x)).symm)

theorem write (h : Cook.Inputs W) (u : Tapes.Present W archive) (ord : Bool) :
    Issued W (fun x ↦ Codec.vecList.pack (Exact.pole (W.N x) ord)) (fun x ↦ time (W.N x)) := by
  refine Column.write (A:=fun x ↦ Exact.pole (W.N x) ord) (Numbers.len h)
    (fun _ ↦ poleSize ..) ?_
  intro β U q i v hi hl
  have ht := result (h.extend v) (u.extend v) hi (fun y ↦ by rw [v.size];exact hl y) ord
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at ht
  exact ht

end Roll
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
