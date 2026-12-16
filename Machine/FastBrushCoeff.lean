import FastBrushBackward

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
namespace Coeff
open Line.ZTransform (load)
variable {I J : α → ℕ}
attribute [local irreducible] Exact.tables

def value (N i : ℕ) :=
  ZTransform.combine (2^workBits N) (Exact.tables N) (Wave.inv N) i

def tab (N : ℕ) :=
  ZTransform.pairsOut N (2^workBits N) (Exact.tables N) (Wave.inv N)
def tape := Arena.column tab

theorem size (N : ℕ) : (tab N).size = N+1 := Array.size_ofFn

theorem exact (N : ℕ) : ZTransform.estimates (tab N) =
    ZTransform.coefficients N N (Exact.tables N) := rfl

theorem atIndex (hu : i < N+1) : load (tab N) i = if i=0 then (0,0) else
    ZTransform.shrink ((2^workBits N)*(2^workBits N)) (value N i) := by
  simp only [tab,ZTransform.pairsOut,ZTransform.loadFn _ hu,value]

theorem combine (h : Cook.Inputs W) (u : Tapes.Present W Wave.combined)
    (hi : Num W.env I) : V W.env (fun x ↦ value (W.N x) (I x)) := by
  have ha := Wave.readMain u hi
  have hb := (Wave.readScale h u hi).mul (Wave.readInv u hi)
  have hd := (Canopy.Active.workShift h).val
  exact ⟨(hd.mul ha.re).add hb.re,(hd.mul ha.im).add hb.im⟩

theorem read (h : Cook.Inputs W) (u : Tapes.Present W Wave.combined) (hi : Num W.env I)
    (hu : ∀ x, I x < W.N x+1) : V W.env (fun x ↦ load (tab (W.N x)) (I x)) := by
  have hd := (Canopy.Active.workShift h).val
  have hv := (combine h u hi).shrink (hd.mul hd)
  refine (V.select (hi.val.equal (Z.const 0)) (V.const 0) hv).eq ?_
  intro x
  rw [atIndex (hu x)]
  simp only [Int.natCast_eq_zero];rfl

theorem write (h : Cook.Inputs W) (u : Tapes.Present W Wave.combined) : Issued.Total W tape :=
  Route.issue (C:=2) (Harmonic.sizeNum h) size (fun _ hn ↦ Harmonic.size hn)
    (fun v hi hu ↦ read (h.extend v) (u.extend v) hi hu)

theorem space : Tapes.LinearSpace tape :=
  Route.spaceColumn (C:=2) size (fun _ hn ↦ Harmonic.size hn)

end Coeff
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
