import FastCookPowers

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

variable {p : Spec}

def ProgramFor (p : Spec) := ∀ {α : Type} {W : World α}, Cook.Inputs W → Spec.Available W p

theorem makePrecursors (a : Small p) (e : ProgramFor p) (h : Cook.Inputs W) :
    Tapes.Makes W (precursors p) :=
  (e h).makeSeed.join a.seedBound.measured
    (fun v s ↦ (e (h.extend v)).makeStates a s)

theorem makeTable (a : Small p) (e : ProgramFor p) (h : Cook.Inputs W) :
    Tapes.Makes W (table p) :=
  (makePrecursors a e h).join (a.seedBound.both a.stateBound).measured
    (fun v s ↦ (e (h.extend v)).exportTable a (Tapes.Present.split s).2)

def ready := (table forward).both ((table inverse).both (table radius))

theorem readyBound : Tapes.Bound ready :=
  forwardSmall.bound.both (inverseSmall.bound.both radiusSmall.bound)

theorem generate (h : Cook.Inputs W) : Tapes.Makes W ready :=
  (makeTable forwardSmall forwardProgram h).both forwardSmall.bound.measured
    ((makeTable inverseSmall inverseProgram h).both inverseSmall.bound.measured
      (makeTable radiusSmall radiusProgram h))

theorem present (ht : Tapes.Present W (table p)) :
    Tapes.Present W (Arena.column p.output) := (Tapes.Present.split ht).2

theorem loaded (ht : Tapes.Present W ready) :
    Tapes.Present W (Arena.column MainFFT.makePhase) ∧
    Tapes.Present W (Arena.column (fun N ↦ (Exact.tables N).twiddle)) ∧
    Tapes.Present W (Arena.column (fun N ↦ (Exact.tables N).scale)) := by
  obtain ⟨hl,hr⟩ := Tapes.Present.split ht
  obtain ⟨ht,hs⟩ := Tapes.Present.split hr
  exact ⟨present hl,present ht,present hs⟩

end Phases
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
