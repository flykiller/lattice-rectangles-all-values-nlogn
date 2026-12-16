import FastCanopyOutput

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
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

noncomputable def complete := Totals.solved.both (Totals.output Signal.accuracy)

def input (N : ℕ) := Signal.payload N Signal.accuracy (Signal.tables N Signal.accuracy)

/-- The executable variant reads the same poles and fills the last column by frequency. -/
def execute (N : ℕ) : Payload :=
  ⟨Ledger.low N,Ledger.high N,samples N Signal.accuracy (Signal.tables N Signal.accuracy)⟩

theorem same (hn : 2 ≤ N) : execute N = input N := by
  rw [execute,Canopy.scatterEq hn]
  rfl

theorem assembled : Arena.Recipe complete := Totals.assembled

structure Supplied (W : World α) : Prop where
  prior : Tapes.Present W (Cook.stored Signal.accuracy)
  groups : Ledger.Supplied W
  samples : Tapes.Present W (Arena.column (fun N ↦ (input N).samples))

theorem Supplied.extend (h : Supplied W) (v : Extends U W q) : Supplied U :=
  ⟨h.prior.extend v,h.groups.extend v,h.samples.extend v⟩

theorem unpack (h : Cook.Inputs W) (a : Tapes.Present W complete) : Supplied W := by
  obtain ⟨u,v⟩ := Tapes.Present.split a
  obtain ⟨_,p,b⟩ := Ledger.unpack h (Fine.loaded h u.split.1).1
  exact ⟨p,b,v⟩

theorem Supplied.read (h : Supplied W) (hi : Num W.env n) :
    V W.env (fun x ↦ Line.ZTransform.load (input (W.N x)).samples (n x)) :=
  Arena.indexed h.samples hi

theorem ready (hn : 2^32 ≤ N) : Fast.Ready N (input N) :=
  ⟨(Ledger.accurate hn).1,(Ledger.accurate hn).2,Totals.sampleSize N Signal.accuracy,
    Signal.accurate hn le_rfl le_rfl⟩

theorem verified : Arena.Recipe complete ∧
    (∀ {α : Type} {W : World α}, Cook.Inputs W → Tapes.Present W complete → Supplied W) ∧
    ∀ N, 2^32 ≤ N → execute N = input N ∧ Fast.Ready N (input N) :=
  ⟨assembled,fun h a ↦ unpack h a,fun _ hn ↦ ⟨same (by omega),ready hn⟩⟩
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
