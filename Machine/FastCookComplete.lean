import FastCookReady

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Safe Panel
variable {g : ℕ} {B I J : α → ℕ}

def group := Weights.prepared Spread.TwoPass.groupBits
def window (g : ℕ) := Weights.prepared (windowBits g)
def setup (g : ℕ) := (window g).both (bank g)
def stored (g : ℕ) := (setup g).both (group.both Phases.ready)

theorem bigInputs (h : Cubes.Grid W) : Cook.Inputs (Frame.big W) :=
  ⟨⟨World.pullNum h.input _,World.pullNum h.root _⟩,fun x ↦ x.property⟩

theorem setupBound (g : ℕ) : Tapes.Bound (setup g) :=
  (Weights.preparedBound (windowLinear g)).both (bankBound g)

theorem setupMake (h : Cook.Inputs W) (g : ℕ) : Tapes.Makes W (setup g) :=
  (Weights.prepare (h.windowParams g)).both (Weights.preparedBound (windowLinear g)).measured
    (Cook.makeBank h g)

theorem groupLinear : BSize.Linear Spread.TwoPass.groupBits := by
  refine ⟨215,fun N _ => ?_⟩
  have := precisionPos N
  have hh := (MainFFT.widthBound N).2.1
  unfold Spread.TwoPass.groupBits Spread.TwoPass.groupGuard
  omega

theorem groupBound : Tapes.Bound group := Weights.preparedBound groupLinear

theorem recipe (g : ℕ) : Arena.Recipe (stored g) := by
  refine ⟨(setupBound g).both (groupBound.both Phases.readyBound),?_⟩
  intro α W t
  have h := bigInputs t
  apply Tapes.Makes.onLarge
  exact (setupMake h g).both (setupBound g).measured
    ((Weights.prepare h.groups).both groupBound.measured (Phases.generate h))

theorem assembled : Arena.Recipe (Assembly.whole.both (stored Signal.accuracy)) :=
  Arena.initial.independent (recipe _)

theorem loaded (a : Tapes.Present W (stored g)) :
    Tapes.Present W (window g) ∧ Tapes.Present W (bank g) ∧ Tapes.Present W group ∧
    Tapes.Present W (Arena.column MainFFT.makePhase) ∧
    Tapes.Present W (Arena.column (fun N ↦ (Exact.tables N).twiddle)) ∧
    Tapes.Present W (Arena.column (fun N ↦ (Exact.tables N).scale)) := by
  obtain ⟨u,v⟩ := Tapes.Present.split a
  obtain ⟨p,q⟩ := Tapes.Present.split u
  obtain ⟨r,s⟩ := Tapes.Present.split v
  exact ⟨p,q,r,Phases.loaded s⟩

theorem groupValue (a : Tapes.Present W group) (hi : Num W.env I) :
    Z W.env (fun x ↦ (Spread.TwoPass.weightData (W.N x)).getD (I x) 0) :=
  Weights.fetch a hi

theorem windowValue (a : Tapes.Present W (window g)) (hi : Num W.env I) :
    Z W.env (fun x ↦ (weightsAt (W.N x) (terms g) (panelBits g (W.N x))).getD (I x) 0) :=
  by simpa only [weightsAt,windowBits] using Weights.fetch (b:=windowBits g) a hi
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
