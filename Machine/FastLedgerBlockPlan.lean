import FastLedgerBlockWrite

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

def present (b : Block) := if 2 < b.cfg.length then 1 else 0
def tablesAt (b : Block) := Array.ofFn fun _ : Fin (present b) ↦ b
def empty : Block := ⟨⟨1,0,0⟩,0,fun _ _ ↦ 0⟩
def plan := (storage.array empty).via tablesAt
def count (b : Block) := b.present + b.present * width b.cfg b.rows + 1
def fee (b : Block) (P : ℕ) := (charge b.cfg b.rows P+3)*b.present+1

theorem measurePlan : Measured plan := Measured.via (Measured.array measure empty) tablesAt

theorem countPlan (b : Block) : (plan.pack b).length = count b := by
  have hw : UniformWidth storage b.tablesAt (width b.cfg b.rows) :=
    UniformWidth.ofFn (f:=fun _ : Fin b.present ↦ b) (fun _ ↦ length _)
  change (storage.arrayWords b.tablesAt).length = _
  rw [hw.length,tablesAt,Array.size_ofFn]
  rfl

theorem supply (h : Packed W plan B) (hl : ∀ x, 2 < (B x).cfg.length) :
    Packed W storage B := by
  have h' : Packed W (storage.array empty) (fun x ↦ (B x).tablesAt) := h
  refine (h'.get (Num.const 0) ?_).eq ?_
  · intro x
    rw [tablesAt,Array.size_ofFn,present,ite_eq_left (hl x)]
    decide
  · intro x
    simp only [tablesAt,Array.getElem_ofFn]

namespace Inputs
variable (h : Inputs W B)
include h

theorem presentNum : Num W.env (fun x ↦ (B x).present) :=
  Num.select (Codec.testLt (Num.const 2) h.cfg.length) (Num.const 1) (Num.const 0)

theorem countNum : Num W.env (fun x ↦ (B x).count) :=
  (h.presentNum.add (h.presentNum.mul h.widthNum)).add (Num.const 1)

theorem prepare :
    Issued W (fun x ↦ plan.pack (B x)) (fun x ↦ (B x).fee (precision (W.N x))) := by
  refine Issued.tabulate (E:=storage) (f:=fun x (_ : Fin (B x).present) ↦ B x)
    (t:=fun x ↦ charge (B x).cfg (B x).rows (precision (W.N x))) measure h.presentNum ?_
  intro β U q i v hi hl
  have hp := (h.extend v).write
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at hp
  exact hp

end Inputs
end Block
end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
