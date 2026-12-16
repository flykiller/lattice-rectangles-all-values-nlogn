import FastLedgerBlock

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
open Line.ZTransform
namespace Strand
open Spectrum
variable {S : α → Spec}
namespace Block
variable {B : α → Block} {b : Bool}

structure Inputs (W : World α) (B : α → Block) : Prop where
  cfg : Given W (fun x ↦ (B x).cfg)
  rows : Num W.env (fun x ↦ (B x).rows)
  pos : ∀ x, 0 < (B x).rows
  cell : ∀ {β : Type} {U : World β} {q : β → α}
    (r : (y : β) → Fin (B (q y)).rows) (i : (y : β) → Fin (B (q y)).cfg.length),
    Extends U W q → Num U.env (fun y ↦ (r y).val) → Num U.env (fun y ↦ (i y).val) →
    V U.env (fun y ↦ (B (q y)).cell (r y) (i y))

namespace Inputs
variable (h : Inputs W B)
include h

theorem extend (v : Extends U W q) : Inputs U (fun y ↦ B (q y)) :=
  ⟨h.cfg.extend v,v.number h.rows,fun _ ↦ h.pos _,fun r i u ↦ h.cell r i (u.trans v)⟩

theorem ready (ha : Packed W tables (fun x ↦ (B x).cfg))
    (r : (x : α) → Fin (B x).rows) (hr : Num W.env (fun x ↦ (r x).val)) :
    ReadyLine W (fun x ↦ (B x).line (r x)) := by
  refine ⟨h.cfg,ha,?_⟩
  intro β U q i v hi hl
  have he : ∀ y, i y < (B (q y)).cfg.length := hl
  refine (h.cell (fun y ↦ r (q y)) (fun y ↦ ⟨i y,he y⟩) v (v.number hr) hi).eq ?_
  intro y
  simp only [line,makeLine,Tensor.extend,dite_eq_left (he y)]

theorem write :
    Issued W (fun x ↦ storage.pack (B x)) (fun x ↦ charge (B x).cfg (B x).rows (precision (W.N x))) := by
  refine Issued.next (F:=tables) (f:=fun x ↦ (B x).cfg) (ys:=fun x ↦ tape.arrayWords (B x).buffers)
    (r:=fun x ↦ (cost (B x).cfg+(cost (B x).cfg+cost (B x).cfg+1)+1+3)*(B x).rows+1)
    h.cfg.prepare tablesMeasure ?_
  intro β U q v hv
  refine Issued.tabulate (E:=tape) (f:=fun y ↦ (B (q y)).line)
    (t:=fun y ↦ cost (B (q y)).cfg+(cost (B (q y)).cfg+cost (B (q y)).cfg+1)+1)
    tapeMeasure (v.number h.rows) ?_
  intro γ T l i w hi hl
  exact ((h.extend (w.trans v)).ready (hv.extend w) (fun z ↦ ⟨i z,hl z⟩) hi).execute

theorem widthNum : Num W.env (fun x ↦ width (B x).cfg (B x).rows) :=
  (((Num.const 18).mul h.cfg.L).add (Num.const 11) |>.add
    ((h.rows.add (h.rows.mul (((Num.const 18).mul h.cfg.L).add (Num.const 17)))).add
      (Num.const 1))).add (Num.const 1)

end Inputs
end Block
end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
