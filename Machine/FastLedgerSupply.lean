import FastLedgerBoth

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
namespace Supply
variable {ord wt : Bool} {D I : α → ℕ}

def common := Group.Combine.prepared.both Windows.archive
def initial (ord wt : Bool) := (Terms.Scan.archive ord wt).both (Kernel.archive ord wt)
def mode (ord wt : Bool) := (initial ord wt).both (Sheets.archive ord wt)
def both (ord : Bool) := (mode ord false).both (mode ord true)
def order (ord : Bool) := (both ord).both (Columns.archive ord)
def poles := (order false).both (order true)
def package := common.both poles

theorem commonRecipe : Arena.Recipe common :=
  Group.Combine.recipe.independent Windows.recipe

theorem modeMeasure (ord wt : Bool) : Measured (mode ord wt) :=
  Tapes.measuredBoth (Sheets.measure ord wt) _

theorem modeSpace (ord wt : Bool) : Tapes.LinearSpace (mode ord wt) :=
  ((Terms.Scan.space ord wt).both (Kernel.space ord wt)).both (Sheets.space ord wt)

theorem orderMeasure (ord : Bool) : Measured (order ord) :=
  Tapes.measuredBoth (Columns.measured ord) _

theorem orderSpace (ord : Bool) : Tapes.LinearSpace (order ord) :=
  ((modeSpace ord false).both (modeSpace ord true)).both (Columns.space ord)

theorem prepare (h : Cook.Inputs W) (g : Tapes.Present W common) (ord wt : Bool) :
    Issued.Total W (initial ord wt) :=
  Issued.Total.both (Terms.Scan.prepare h g.split.2 ord wt) (Terms.Scan.measured ord wt)
    (Issued.total (Kernel.run h ord wt) 81 (fun _ hn ↦ Kernel.time hn))

theorem inputs (h : Cook.Inputs W) (g : Tapes.Present W common)
    (r : Tapes.Present W (initial ord wt)) : Sheets.Inputs W ord wt :=
  ⟨h,Group.Combine.loaded h g.split.1,r.split.1,r.split.2⟩

theorem build (h : Cook.Inputs W) (g : Tapes.Present W common) (ord wt : Bool) :
    Issued.Total W (mode ord wt) := by
  apply Issued.Total.next (prepare h g ord wt) (Tapes.measuredBoth (Kernel.measure ord wt) _)
  intro β U q v a
  exact Sheets.run (inputs (h.extend v) (g.extend v) a)

theorem ready (h : Cook.Inputs W) (g : Tapes.Present W common)
    (r : Tapes.Present W (mode ord wt)) : Sheets.Ready W ord wt :=
  ⟨inputs h g r.split.1,r.split.2⟩

theorem column (h : Cook.Inputs W) (g : Tapes.Present W common) (ord : Bool) :
    Issued.Total W (order ord) := by
  have hr : Issued.Total W (both ord) :=
    Issued.Total.both (build h g ord false) (modeMeasure ord false) (build h g ord true)
  apply Issued.Total.next hr (Tapes.measuredBoth (modeMeasure ord true) _)
  intro β U q v a
  have hu := h.extend v
  have hv := g.extend v
  exact Columns.run ⟨ready hu hv a.split.1,ready hu hv a.split.2⟩

theorem recipe : Arena.Recipe package := by
  refine Issued.chain commonRecipe (Tapes.measuredBoth (orderMeasure true) _)
    ((orderSpace false).both (orderSpace true)) ?_
  intro α W h g
  exact Issued.Total.both (column h g false) (orderMeasure false) (column h g true)

end Supply
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
