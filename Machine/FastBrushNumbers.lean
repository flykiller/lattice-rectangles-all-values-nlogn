import FastBrushFlat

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
namespace Chunk
variable {d' r b u : ℕ}

namespace Numbers
variable {I : α → ℕ} (h : Cook.Inputs W)
include h

theorem batchSize : Num W.env (fun x ↦ length (W.N x)) := (h.input.div h.digits).add (Num.const 1)
theorem count : Num W.env (fun x ↦ rounds (W.N x)) := (Num.const 16).mul h.digits
theorem span : Num W.env (fun x ↦ ways (W.N x)) :=
  ((Num.const 4).mul h.root).sub (Num.const 1)

theorem modulus (hi : Num W.env I) : Num W.env (fun x ↦ degree (W.N x) (I x)) :=
  (hi.mod (span h)).add (Num.const 1)

theorem index (hi : Num W.env I) : Num W.env (fun x ↦ rank (W.N x) (I x)) :=
  hi.div (span h)

theorem stencil : Num W.env (fun x ↦ wideWidth (W.N x)) :=
  (Ledger.Windows.widthNum h).eq (fun _ ↦ widthEq _)

theorem nodes : Num W.env (fun x ↦ nodeCount (W.N x)) :=
  (Num.const 2).mul (Ledger.Windows.widthNum h)

theorem rows : Num W.env (fun x ↦ entries (W.N x)) := (batchSize h).mul (nodes h)
theorem len : Num W.env (fun x ↦ MainFFT.len (W.N x)) := Cook.Phases.Numbers.size h

theorem guard : Num W.env (fun x ↦ TwoPass.guard (W.N x)) :=
  (((Num.const 12).mul (stencil h)).add ((Num.const 5).mul h.digits)).add (Num.const 26)

theorem bits : Num W.env (fun x ↦ bitsIn (W.N x)) := h.fftDigits.add (guard h)

theorem input : UnitAt W (fun x ↦ bitsIn (W.N x)) := by
  refine ⟨bits h,Scale.unitOfLinear (bits h) ⟨490,fun N hn ↦ ?_⟩⟩
  have := inputWidth (N:=N) (by omega)
  have := precisionPos N
  omega

theorem round : UnitAt W (fun x ↦ TwoPass.guard (W.N x)) := by
  refine ⟨guard h,Scale.unitOfLinear (guard h) ⟨490,fun N hn ↦ ?_⟩⟩
  have := inputWidth (N:=N) (by omega)
  have := precisionPos N
  unfold bitsIn at *
  omega

end Numbers
end Chunk
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
