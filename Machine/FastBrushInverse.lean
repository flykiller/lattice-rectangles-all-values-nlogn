import FastBrushEvaluate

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
namespace Wave
open Line.ZTransform (load)
variable {I J : α → ℕ} {R : ℕ → Spectrum.Job} {ord : Bool}

def inverse (N : ℕ) : Spectrum.Job :=
  ⟨workBits N,grid N,(Exact.tables N).twiddle,(Exact.tables N).samples,Safe.levels N⟩

theorem inverseLength (N : ℕ) (hn : 2^32 ≤ N) : (inverse N).length ≤ 4*N :=
  (gridBounds N (by omega)).2.1

theorem inverseDepth (N : ℕ) (hn : 2^32 ≤ N) : (inverse N).depth ≤ 3*precision N := by
  have hh := SharedFFT.stages (N:=N) (by omega)
  have := precisionPos N
  change Safe.levels N ≤ _
  omega

theorem norm (hn : 2^32 ≤ N) (i : ℕ) :
    ‖unpack (workBits N) (ZTransform.phase (grid N) (Exact.tables N).twiddle i)‖ ≤ 2 := by
  have hp := (gridBounds N (by omega)).1
  have hi := Nat.mod_lt i (show 0 < grid N by omega)
  have h := ((Exact.admissible hn).1 _ hi).trans (stepSmall _)
  have he : ‖(root (grid N))⁻¹ ^ (i%grid N)‖ = 1 := by
    rw [norm_pow,norm_inv,Panel.unitRoot,inv_one,one_pow]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h he.le).trans_eq (by norm_num))

theorem samples (h : Cook.Inputs W) (u : Tapes.Present W Join.solved) :
    Tapes.Present W (Arena.column (fun N ↦ (Exact.tables N).samples)) :=
  (Join.prior h u).samples

theorem backward (h : Cook.Inputs W) (u : Tapes.Present W Join.solved) :
    Spectrum.Access W (fun x ↦ inverse (W.N x)) := by
  have ht := (Cook.loaded (Join.prior h u).prior).2.2.2.2.1
  exact access (R:=inverse) (Cook.Phases.Numbers.level h) ⟨3,fun _ hx ↦ inverseDepth _ hx⟩
    h.modulus (Canopy.Active.workShift h) (samples h u) ht (fun x ↦ norm (h.large x))

end Wave
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
