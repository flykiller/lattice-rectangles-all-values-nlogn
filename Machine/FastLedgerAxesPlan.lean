import FastLedgerAxesCycle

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
namespace Axes
open Line.ZTransform
variable {d' e' r l b H A u v z : ℕ} {dir : Bool}
open Strand
variable {S : α → Shape} {B : α → Task} {R : α → Layer} {b' : α → ℕ}

def fee (P : ℕ) (B : Task) (j : ℕ) := rate B.span P (B.route.getD j 0)

theorem Given.move (h : Given W B) (dir : Bool) (hi : Num W.env n)
    (hj : ∀ x, n x < (B x).steps) (g : Packed W memory (fun x ↦ layers (B x) dir (n x))) :
    Issued W (fun x ↦ memory.pack (layers (B x) dir (n x+1)))
      (fun x ↦ fee (precision (W.N x)) (B x) (n x)) := by
  let R := fun x ↦ (B x).layer dir (n x)
  have hc : Live W (fun x ↦ (B x).span) R := recover g
  have hm := h.board.turn hi hj
  have ht (x : α) := tile (B:=B x) (h.board.positive x) (hj x) dir
  have hu := h.packet dir (n:=fun x ↦ n x+1) hj
  have he : (fun x ↦ (B x).layer dir (n x+1)) =
      (fun x ↦ Layer.step dir (B x).bits (R x) ((B x).route[n x]'(hj x))) :=
    funext (fun x ↦ Task.here (B x) dir (hj x))
  simp only [congrFun he] at hu
  have hv := hc.cycle h.size h.bits hm ht dir hu
  refine Issued.bound (hv.eq ?_) ?_
  · intro x
    rw [layers,Task.here _ _ (hj x)];rfl
  · intro x _
    rw [fee,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hj x),Option.getD_some]
    exact le_rfl

theorem Given.plan (h : Given W B) (dir : Bool) :
    Layers.Plan W memory (fun x ↦ (B x).steps) (fun x ↦ layers (B x) dir)
      (fun x ↦ fee (precision (W.N x)) (B x)) := by
  refine ⟨h.steps,(((Num.const 357).mul h.size).add (Num.const 9)).eq
    (fun x ↦ (space (B x) dir 0).symm),fun x i _ ↦ by rw [space,space],h.compact dir,?_⟩
  intro β U q i v hi hl a
  have g := (h.extend v).move dir hi hl a
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at g
  exact g.emit

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
