import FastCookBank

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
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Safe Line.ZTransform
namespace Phases

theorem mainSize (N : ℕ) (hn : 2^32 ≤ N) : MainFFT.len N ≤ 8*N := by
  rw [MainFFT.len,MainFFT.stages,pow_add]
  have hu := Nat.pow_pred_clog_lt_self 2 (show 1 < N by omega)
  have he : 0 < Nat.clog 2 N := Nat.clog_pos (by decide) (by omega)
  have hl : 2^Nat.clog 2 N = 2^(Nat.clog 2 N-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel he]
  rw [hl]
  rw [Nat.pred_eq_sub_one] at hu
  omega

theorem mainLinear : BSize.Linear MainFFT.seedBits :=
  ⟨214,fun N _ => by have := precisionPos N;have := (MainFFT.widthBound N).2.2;omega⟩

theorem inverseLinear : BSize.Linear ZTransform.high := by
  refine ⟨196,fun N hn => ?_⟩
  have hh := Safe.bitsLinear (N:=N) (by omega)
  have ht := Safe.placesBound (N:=N) (by omega)
  have hu : Safe.levels N ≤ workBits N := by unfold workBits; omega
  have := Signal.digitsLarge hn
  unfold ZTransform.high ZTransform.extra
  omega

namespace Numbers
variable (h : Cook.Inputs W)
include h

theorem level : Num W.env (fun x ↦ Safe.levels (W.N x)) :=
  Scale.ceilLog (((((Num.const 3).mul h.input).add (Num.const 1)).div (Num.const 2)).add
    (Num.const 1))

theorem place : Num W.env (fun x ↦ Safe.places (W.N x)) := by
  have u := ((Num.const 126).mul (((Num.const 2).mul h.digits).add (Num.const 69))).mul h.input
  have t := (Num.const 125).mul h.modulus
  exact (Num.const 4).add (((u.add t).sub (Num.const 1)).div t)

theorem work : Num W.env (fun x ↦ workBits (W.N x)) :=
  (((place h).add (Scale.ceilLog ((level h).add (Num.const 1)))).max
    ((Num.const 4).add (level h))).add ((Num.const 4).add ((level h).mul (Num.const 3)))

theorem plus : Num W.env (fun x ↦ ZTransform.extra (W.N x)) :=
  ((level h).add (place h)).add (Num.const 4)

theorem top : Num W.env (fun x ↦ ZTransform.high (W.N x)) :=
  (work h).add (plus h)

theorem size : Num W.env (fun x ↦ MainFFT.len (W.N x)) := by
  apply Scale.shift h.stages
  refine ⟨3,fun x _ => ?_⟩
  have := precisionPos (W.N x)
  have := (MainFFT.widthBound (W.N x)).1
  change MainFFT.stages (W.N x) ≤ _
  omega

theorem offset : Num W.env (fun x ↦ MainFFT.stages (W.N x)+0+4) :=
  (h.stages.add (Num.const 0)).add (Num.const 4)

theorem phaseBits : Num W.env (fun x ↦ MainFFT.seedBits (W.N x)) :=
  h.fftDigits.add (offset h)

end Numbers
end Phases
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
