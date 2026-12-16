import FastLedgerConvolveInputs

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
namespace Convolve
open Line.ZTransform Strand Ledger.Axes
variable {d' e' r l b H A : ℕ} {dir : Bool}
variable {J : α → Job}

def pair (J : Job) := (J.left,J.right)
def pairCode := (Axes.completed false).pair (Axes.completed false)
def charge (P : ℕ) (D : Job) := Axes.budget P D.left

theorem measurePair : Measured pairCode := Measured.pair (Axes.measured false) _

theorem Inputs.pair (h : Inputs W J) :
    Issued W (fun x ↦ pairCode.pack (Convolve.pair (J x)))
      (fun x ↦ charge (precision (W.N x)) (J x)+charge (precision (W.N x)) (J x)+1) := by
  refine Issued.next (F:=Axes.completed false) (f:=fun x ↦ (J x).left)
    (ys:=fun x ↦ (Axes.completed false).pack (J x).right)
    (r:=fun x ↦ charge (precision (W.N x)) (J x)) (execute h.left false h.readLeft)
    (Axes.measured false) ?_
  exact fun v _ ↦ (execute h.right false h.readRight).extend v

theorem product (h : Inputs W J) (g : Packed W pairCode (fun x ↦ pair (J x))) :
    Available W (fun x ↦ (J x).inverse) := by
  have ha : Packed W (Axes.completed false) (fun x ↦ (J x).left) := g.split.1
  have hb : Packed W (Axes.completed false) (fun x ↦ (J x).right) := g.split.2
  intro β U q i v hi hl
  have hv := view false (ha.extend v) hi hl
  have hw := view false (hb.extend v) hi hl
  exact (hv.mul hw).shrink (h.work.extend v).unit.val

def all (J : Job) := (pair J,J.inverse)
def allCode := pairCode.pair (Axes.completed true)
def stageCost (P : ℕ) (D : Job) := charge P D+charge P D+1+charge P D+1

theorem measureAll : Measured allCode := Measured.pair (Axes.measured true) _

theorem Inputs.passes (h : Inputs W J) :
    Issued W (fun x ↦ allCode.pack (all (J x))) (fun x ↦ stageCost (precision (W.N x)) (J x)) := by
  refine Issued.next (F:=pairCode) (f:=fun x ↦ Convolve.pair (J x))
    (ys:=fun x ↦ (Axes.completed true).pack (J x).inverse)
    (r:=fun x ↦ charge (precision (W.N x)) (J x)) h.pair measurePair ?_
  intro β U q v a
  have g := execute (h.extend v).inverse true (product (h.extend v) a)
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at g
  exact g

end Convolve
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
