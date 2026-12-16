import FastLedgerSupply
import FastSignalPayload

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
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

noncomputable def prior := Assembly.whole.both (Cook.stored Signal.accuracy)
noncomputable def complete := prior.both Supply.package

theorem assembled : Arena.Recipe complete :=
  Cook.assembled.independent Supply.recipe

structure Supplied (W : World α) : Prop where
  indices : Group.Combine.Data W (fun x ↦ Group.Factors.span (W.N x))
  rows : ∀ ord, Tapes.Present W (Columns.archive ord)

theorem Supplied.extend (h : Supplied W) (v : Extends U W q) : Supplied U := by
  have g := h.indices.extend v
  have he : (fun y ↦ Group.Factors.span (W.N (q y))) = (fun y ↦ Group.Factors.span (U.N y)) :=
    funext fun y ↦ by rw [v.size]
  exact ⟨he ▸ g,fun ord ↦ (h.rows ord).extend v⟩

theorem loaded (h : Cook.Inputs W) (g : Tapes.Present W Supply.package) : Supplied W := by
  obtain ⟨a,b⟩ := Tapes.Present.split g
  refine ⟨Group.Combine.loaded h a.split.1,?_⟩
  intro ord
  cases ord
  · exact b.split.1.split.2
  · exact b.split.2.split.2

theorem unpack (h : Cook.Inputs W) (g : Tapes.Present W complete) :
    Tapes.Present W Assembly.whole ∧ Tapes.Present W (Cook.stored Signal.accuracy) ∧ Supplied W :=
  ⟨g.split.1.split.1,g.split.1.split.2,loaded h g.split.2⟩

def low (N : ℕ) :=
  (Signal.payload N Signal.accuracy (Signal.tables N Signal.accuracy)).low
def high (N : ℕ) :=
  (Signal.payload N Signal.accuracy (Signal.tables N Signal.accuracy)).highOrder

theorem Supplied.read {D : α → ℕ} (h : Supplied W) (hd : Num W.env D)
    (hl : ∀ x, D x ∈ Ico 1 (4*(W.N x).sqrt)) (u : ∀ x, Poles.U (D x))
    (hu : Num W.env (fun x ↦ val (u x))) :
    V W.env (fun x ↦ low (W.N x) ⟨D x,u x⟩) ∧
    V W.env (fun x ↦ high (W.N x) ⟨D x,u x⟩) :=
  ⟨Columns.read (h.rows false) h.indices hd hl u hu,Columns.read (h.rows true) h.indices hd hl u hu⟩

theorem accurate (hn : 2^32 ≤ N) :
    Spread.TwoPass.Transfer.Accurate N false (low N) ∧ Spread.TwoPass.Transfer.Accurate N true (high N) :=
  ⟨Machine.fastOrderGood (by omega : 2 ≤ N) false,Machine.fastOrderGood (by omega : 2 ≤ N) true⟩

theorem verified : Arena.Recipe complete ∧
    (∀ {α : Type} {W : World α}, Cook.Inputs W → Tapes.Present W complete →
      ∀ {D : α → ℕ}, Num W.env D → (∀ x, D x ∈ Ico 1 (4*(W.N x).sqrt)) →
        ∀ u : (x : α) → Poles.U (D x), Num W.env (fun x ↦ val (u x)) →
          V W.env (fun x ↦ low (W.N x) ⟨D x,u x⟩) ∧ V W.env (fun x ↦ high (W.N x) ⟨D x,u x⟩)) ∧
    (∀ N, 2^32 ≤ N → Spread.TwoPass.Transfer.Accurate N false (low N) ∧ Spread.TwoPass.Transfer.Accurate N true (high N)) :=
  ⟨assembled,fun h g ↦ (unpack h g).2.2.read,fun _ hn ↦ accurate hn⟩
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
