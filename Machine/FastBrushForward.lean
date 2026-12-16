import FastBrushAccess

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 155000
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

def pair := (tape (main false)).both (tape (main true))
noncomputable def solved := Harmonic.complete.both pair

theorem measurePair : Measured pair := Measured.pair measure _
theorem spacePair : Tapes.LinearSpace pair :=
  (space (mainLength (ord:=false))).both (space (mainLength (ord:=true)))

theorem write (h : Cook.Inputs W) (u : Tapes.Present W Roll.complete) (ord : Bool) :
    Issued.Total W (tape (main ord)) :=
  issue mainLength mainDepth (forward h u ord)

theorem assembled : Arena.Recipe solved :=
  Issued.chain Harmonic.assembled measurePair spacePair
    (fun h a ↦ Issued.Total.both (write h (Harmonic.prior a) false) measure
      (write h (Harmonic.prior a) true))

theorem present (u : Tapes.Present W solved) (ord : Bool) :
    Tapes.Present W (tape (main ord)) := by
  cases ord
  · exact u.split.2.split.1
  · exact u.split.2.split.2

theorem exact (N : ℕ) (ord : Bool) : out (main ord) N = (Exact.pass N ord).data := rfl

theorem fetch (u : Tapes.Present W solved) (hi : Num W.env I) (ord : Bool) :
    V W.env (fun x ↦ load (Exact.pass (W.N x) ord).data (I x)) :=
  (Wave.read (R:=main ord) (present u ord) hi).eq (fun x ↦
    congrArg (fun A ↦ load A (I x)) (Wave.exact (W.N x) ord))

end Wave
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
