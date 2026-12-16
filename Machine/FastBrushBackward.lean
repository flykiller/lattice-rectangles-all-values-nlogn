import FastBrushInverse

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

noncomputable def combined := Join.solved.both (tape inverse)
def inv (N : ℕ) :=
  ZTransform.transform (2^workBits N) (Safe.levels N) (Exact.tables N)

theorem invEq (N : ℕ) : out inverse N = (inv N).data := rfl
theorem invSpace : Tapes.LinearSpace (tape inverse) := space inverseLength
theorem backwardIssue (h : Cook.Inputs W) (u : Tapes.Present W Join.solved) :
    Issued.Total W (tape inverse) := issue inverseLength inverseDepth (backward h u)

theorem together : Arena.Recipe combined :=
  Issued.chain Join.assembled measure invSpace (fun h a ↦ backwardIssue h a)

theorem readInv (u : Tapes.Present W combined) (hi : Num W.env I) :
    V W.env (fun x ↦ load (inv (W.N x)).data (I x)) :=
  (Wave.read (R:=inverse) u.split.2 hi).eq (fun x ↦
    congrArg (fun A ↦ load A (I x)) (invEq _))

theorem readMain (u : Tapes.Present W combined) (hi : Num W.env I) :
    V W.env (fun x ↦ load (Exact.tables (W.N x)).main (I x)) :=
  Arena.indexed (A:=fun N ↦ (Exact.tables N).main) (Join.mainColumn u.split.1) hi

theorem readScale (h : Cook.Inputs W) (u : Tapes.Present W combined) (hi : Num W.env I) :
    V W.env (fun x ↦ load (Exact.tables (W.N x)).scale (I x)) :=
  Arena.indexed (A:=fun N ↦ (Exact.tables N).scale)
    (Cook.loaded (Join.prior h u.split.1).prior).2.2.2.2.2 hi

end Wave
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
