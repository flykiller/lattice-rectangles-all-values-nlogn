import FastBrushCoeff

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 99000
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

open Line.ZTransform (load)
variable {I : α → ℕ}
attribute [local irreducible] Exact.columns Exact.input Signal.tables

noncomputable def complete := Wave.combined.both Coeff.tape
def estimates (N : ℕ) := ZTransform.estimates (Coeff.tab N)

theorem assembled : Arena.Recipe complete :=
  Issued.chain Wave.together Route.measureColumn Coeff.space (fun h a ↦ Coeff.write h a)

theorem present (u : Tapes.Present W complete) : Tapes.Present W Coeff.tape := u.split.2

theorem read (u : Tapes.Present W complete) (hi : Num W.env I) (ord : Bool) :
    Z W.env (fun x ↦ estimates (W.N x) ord (I x)) := by
  have hh := Arena.indexed (A:=Coeff.tab) (present u) hi
  cases ord
  · exact hh.re
  · exact hh.im

theorem ready (hn : 2^32 ≤ N) : Rectangles.FastSieve.exactInput N (estimates N) := by
  rw [estimates,Coeff.exact]
  exact Exact.afterRounding hn

theorem same (hn : 2^32 ≤ N) :
    Signal.run N = (Rectangles.FastSieve.recover N (estimates N)).data := by
  have h : 2 ≤ N := by omega
  simp only [Signal.run,ite_eq_left hn,Signal.large,Fast.compute,Front.program,ite_eq_left h,
    Final.capacity,ZTransform.compute,ZTransform.run,estimates,Coeff.tab,Wave.inv,
    Exact.tables,Exact.data,Exact.columns,Exact.input,ZTransform.prepared]

theorem verified : Arena.Recipe complete ∧
    (∀ {α : Type} {W : World α}, Tapes.Present W complete → ∀ {I : α → ℕ},
      Num W.env I → ∀ ord, Z W.env (fun x ↦ estimates (W.N x) ord (I x))) ∧
    ∀ N, 2^32 ≤ N → Rectangles.FastSieve.exactInput N (estimates N) ∧
      Signal.run N = (Rectangles.FastSieve.recover N (estimates N)).data :=
  ⟨assembled,fun u _ hi ord ↦ read u hi ord,fun _ hn ↦ ⟨ready hn,same hn⟩⟩
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
