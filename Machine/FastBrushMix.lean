import FastBrushForward
import FastExactJoin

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

def total (N : ℕ) := (Exact.data N).main
def column := Arena.column total
noncomputable def solved := Wave.solved.both column

theorem length (N : ℕ) : (total N).size = N+1 := by
  change (MainFFT.evaluate N N (Exact.columns N).poles).data.size = _
  rw [MainFFT.evaluate]
  exact Array.size_ofFn

theorem address (h : Cook.Inputs W) (hi : Num W.env I) :
    Num W.env (fun x ↦ MainFFT.address (W.N x) (I x)) := by
  have hh := (Harmonic.sizeNum h).div (Num.const 2)
  exact ((hi.val.sub hh.val).mod (Cook.Phases.Numbers.size h).val).toNat

theorem result (h : Cook.Inputs W) (u : Tapes.Present W Wave.solved) (hi : Num W.env I)
    (hl : ∀ x, 0 < I x) (hu : ∀ x, I x ≤ W.N x) :
    V W.env (fun x ↦ Exact.result (W.N x) (I x)) := by
  have ha := Wave.fetch u (address h hi) false
  have hb := Wave.fetch u (address h hi) true
  have hc := Harmonic.read u.split.1 hi hl hu
  have hr : V W.env (fun x ↦ ((I x:ℤ),0)) := ⟨hi.val,Z.const 0⟩
  have ht : V W.env (fun x ↦ (0,(I x:ℤ)^2)) := ⟨Z.const 0,hi.val.pow 2⟩
  exact (ha.add (hr.mul hb)).add (ht.mul hc)

theorem shift (h : Cook.Inputs W) :
    Shift W.env (fun x ↦ MainFFT.bits (W.N x) - workBits (W.N x)) := by
  have hw : UnitAt W (fun x ↦ workBits (W.N x)) :=
    ⟨Cook.Phases.Numbers.work h,Canopy.Active.workShift h⟩
  exact ((Wave.mainBits h).sub hw).unit

theorem atIndex (hu : i < N+1) : load (total N) i = if i=0 then (0,0) else
    ZTransform.shrink (2^(MainFFT.bits N-workBits N)) (Exact.result N i) := by
  change load (MainFFT.evaluate N N (Exact.columns N).poles).data i = _
  simp only [MainFFT.evaluate,ZTransform.loadFn _ hu]
  rfl

end Join
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
