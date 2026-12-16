import FastBrushWave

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

theorem access (hd : Num W.env (fun x ↦ (R (W.N x)).depth))
    (hs : Scale.Sized W (fun x ↦ (R (W.N x)).depth))
    (hp : Num W.env (fun x ↦ (R (W.N x)).period))
    (hb : Shift W.env (fun x ↦ (R (W.N x)).bits))
    (ha : Tapes.Present W (Arena.column (fun N ↦ (R N).input)))
    (ht : Tapes.Present W (Arena.column (fun N ↦ (R N).roots)))
    (unit : ∀ x i, ‖unpack (R (W.N x)).bits
      (ZTransform.phase (R (W.N x)).period (R (W.N x)).roots i)‖ ≤ 2) :
    Spectrum.Access W (fun x ↦ R (W.N x)) := by
  refine Strand.regular hd hs hb ?_ ?_ unit
  · intro β U q i v hi _
    have hu := Arena.indexed (A:=fun N ↦ (R N).input) (ha.extend v) hi
    rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at hu
    exact hu
  · intro β U q i v hi _
    have hu := Arena.indexed (A:=fun N ↦ (R N).roots) (ht.extend v) (hi.mod (v.number hp))
    rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at hu
    exact hu

def main (ord : Bool) (N : ℕ) : Spectrum.Job :=
  ⟨MainFFT.bits N,MainFFT.len N,MainFFT.makePhase N,Exact.pole N ord,MainFFT.stages N⟩

theorem mainLength (N : ℕ) (hn : 2^32 ≤ N) : (main ord N).length ≤ 8*N :=
  Cook.Phases.mainSize _ hn

theorem mainDepth (N : ℕ) (_hn : 2^32 ≤ N) : (main ord N).depth ≤ 3*precision N := by
  have := precisionPos N
  have := (MainFFT.widthBound N).1
  change MainFFT.stages N ≤ _
  omega

theorem mainBits (h : Cook.Inputs W) : UnitAt W (fun x ↦ MainFFT.bits (W.N x)) := by
  refine ⟨h.fftDigits,Scale.unitOfLinear (a:=MainFFT.bits) h.fftDigits ⟨207,?_⟩⟩
  intro N _
  have := (MainFFT.widthBound N).2.1
  have := precisionPos N
  omega

theorem forward (h : Cook.Inputs W) (u : Tapes.Present W Roll.complete) (ord : Bool) :
    Spectrum.Access W (fun x ↦ main ord (W.N x)) :=
  access (R:=main ord) h.stages ⟨3,fun _ hx ↦ mainDepth (ord:=ord) _ hx⟩
    (Cook.Phases.Numbers.size h) (mainBits h).unit (Roll.present u ord)
    (Cook.loaded (Roll.prior h u).prior).2.2.2.1 (fun _ i ↦ Exact.phaseNorm _ i)

end Wave
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
