import FastCanopyBlend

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
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Active
open Panel
variable {g : ℕ} {S J : α → ℕ}
variable {u v : α → Digits.Code}

theorem workLinear : BSize.Linear Safe.workBits := by
  refine ⟨7,fun N hn ↦ ?_⟩
  have := Safe.bitsLinear (N:=N) (by omega)
  have := Signal.largePrecision hn
  omega

theorem workShift (h : Cook.Inputs W) : Shift W.env (fun x ↦ Safe.workBits (W.N x)) :=
  Scale.unitOfLinear (Cook.Phases.Numbers.work h) workLinear

theorem slackShift (h : Cook.Inputs W) : Shift W.env (fun x ↦ Signal.slack (W.N x)) :=
  (Scale.unitOfLinear ((h.digits.add (Num.const 1)).div (Num.const 2))
    (a:=fun N ↦ Signal.halfBits (precision N)) ⟨1,fun N hn ↦ by
      have := Signal.largePrecision hn
      change Signal.halfBits (precision N) ≤ 1*precision N
      unfold Signal.halfBits
      omega⟩).add (Shift.const 5)

theorem termShift (h : Cook.Inputs W) : Shift W.env (fun x ↦ Signal.bits (W.N x)) :=
  (workShift h).add (slackShift h)

attribute [local irreducible] RadialNode.prepare matrixBits Catalogue.columns Catalogue.bitsQ

def body (g : ℕ) : Body :=
  fun N ↦ Signal.term N g (Signal.tables N g)

theorem eval (h : Cook.Inputs W) (a : Fine.Ready W g) (z : Tapes.Present W Assembly.whole)
    (hs : Num W.env S) (hj : Num W.env J) :
    V W.env (fun x ↦ body g (W.N x) (S x) (J x)) :=
  (signal h a z hs hj).eval _ (termShift h)

theorem full (h : Cook.Inputs W) (a : Tapes.Present W Fine.solved) :
    Evaluates W (body Signal.accuracy) := by
  obtain ⟨u,b⟩ := Fine.loaded h a
  have z := (Ledger.unpack h u).1
  exact ⟨h,fun v hs hj _ _ ↦ eval (h.extend v) (b.extend v) (z.extend v) hs hj⟩

end Active
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
