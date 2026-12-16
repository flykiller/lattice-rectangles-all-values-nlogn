import FastLedgerKernelRead
import FastDemand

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
namespace Sheets
open Strand
variable {I J D E R : α → ℕ} {a' b' d' e' r l : ℕ} {ord wt : Bool}

def sources (ord wt : Bool) :=
  ((Windows.archive.both (Terms.Scan.archive ord wt)).both (Kernel.archive ord wt))

theorem prepare (ord wt : Bool) : Arena.Recipe (sources ord wt) := by
  refine Arena.Recipe.independent ?_ (Kernel.recipe ord wt)
  exact Issued.chain Windows.recipe (Terms.Scan.measured ord wt) (Terms.Scan.space ord wt)
    (fun h g ↦ Terms.Scan.prepare h g ord wt)

structure Inputs (W : World α) (ord wt : Bool) : Prop extends ctx : Cook.Inputs W where
  groups : Group.Combine.Data W (fun x ↦ Group.Factors.span (W.N x))
  rows : Tapes.Present W (Terms.Scan.archive ord wt)
  kernels : Tapes.Present W (Kernel.archive ord wt)

theorem loaded (h : Cook.Inputs W) (u : Tapes.Present W Group.Combine.prepared)
    (g : Tapes.Present W (sources ord wt)) : Inputs W ord wt :=
  ⟨h,Group.Combine.loaded h u,(g.split.1).split.2,g.split.2⟩

theorem Inputs.extend (h : Inputs W ord wt) (v : Extends U W q) : Inputs U ord wt := by
  have a := h.groups.extend v
  have he : (fun y ↦ Group.Factors.span (W.N (q y))) = (fun y ↦ Group.Factors.span (U.N y)) :=
    funext fun y ↦ by rw [v.size]
  exact ⟨h.ctx.extend v,he ▸ a,h.rows.extend v,h.kernels.extend v⟩

theorem batch (h : Cook.Inputs W) : UnitAt W (fun x ↦ Tensor.batchBits (W.N x)) := by
  have hb : Num W.env (fun x ↦ 26*precision (W.N x)) := (Num.const 26).mul h.digits
  have hs : UnitAt W (fun x ↦ 26*precision (W.N x)) :=
    ⟨hb,Scale.unitOfLinear (a:=fun N ↦ 26*precision N) hb (BSize.Linear.bit.mul 26)⟩
  exact ((Windows.floor h).add hs).add (UnitAt.fixed 124)

theorem read (h : Cook.Inputs W) : UnitAt W (fun x ↦ Machine.readBits (W.N x)) := by
  have hb : Num W.env (fun x ↦ 22*(precision (W.N x)+3)) :=
    (Num.const 22).mul (h.digits.add (Num.const 3))
  have hs : UnitAt W (fun x ↦ 22*(precision (W.N x)+3)) :=
    ⟨hb,Scale.unitOfLinear (a:=fun N ↦ 22*(precision N+3)) hb
      ((BSize.Linear.bit.add (BSize.Linear.fixed 3)).mul 22)⟩
  exact ((Windows.floor h).add hs).add (UnitAt.fixed 28)

end Sheets
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
