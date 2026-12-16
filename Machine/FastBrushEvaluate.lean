import FastBrushMix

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
namespace Join
open Line.ZTransform (load)
variable {I J : α → ℕ}
attribute [local irreducible] Exact.columns MainFFT.makePhase

theorem read (h : Cook.Inputs W) (u : Tapes.Present W Wave.solved) (hi : Num W.env I)
    (hu : ∀ x, I x < W.N x+1) : V W.env (fun x ↦ load (total (W.N x)) (I x)) := by
  have hw := result h u (hi.max (Num.const 1)) (fun _ ↦ by omega)
    (fun x ↦ by have := hu x;have := h.large x;omega)
  have ht := hw.shrink (shift h).val
  refine (V.select (hi.val.equal (Z.const 0)) (V.const 0) ht).eq ?_
  intro x
  rw [atIndex (hu x)]
  by_cases hz : I x = 0
  · simp only [hz,Nat.cast_zero,ite_true];rfl
  · have hh : (I x : ℤ) ≠ 0 := by omega
    rw [ite_eq_right hh,ite_eq_right hz,max_eq_left (by omega : 1 ≤ I x)]

theorem write (h : Cook.Inputs W) (u : Tapes.Present W Wave.solved) : Issued.Total W column :=
  Route.issue (C:=2) (Harmonic.sizeNum h) length (fun _ hn ↦ Harmonic.size hn)
    (fun v hi hu ↦ read (h.extend v) (u.extend v) hi hu)

theorem assembled : Arena.Recipe solved :=
  Issued.chain Wave.assembled Route.measureColumn (Route.spaceColumn (C:=2) length
    (fun _ hn ↦ Harmonic.size hn)) (fun h a ↦ write h a)

theorem mainColumn (u : Tapes.Present W solved) :
    Tapes.Present W (Arena.column (fun N ↦ (Exact.tables N).main)) := u.split.2

theorem prior (h : Cook.Inputs W) (u : Tapes.Present W solved) : Canopy.Supplied W :=
  Roll.prior h (Harmonic.prior u.split.1.split.1)

end Join
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
