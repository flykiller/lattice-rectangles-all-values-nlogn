import FastCanopySelect
import FastCookComplete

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
namespace Coarse
open Panel
variable {g : ℕ} {I J R L' : α → ℕ}

def component (N g i j : ℕ) (b : Bool) (r l : ℕ) :=
  Panel.term N (terms g) b r (node N (coarse N) i j)
    (fromTable (weightsAt N (terms g) (Cook.panelBits g N))) l

def word (N g i j : ℕ) (b : Bool) (r l : ℕ) :=
  (component N g i j b r l).eval (Cook.panelBits g N + Digits.extra N.sqrt)

theorem power (h : Cook.Inputs W) (hi : Num W.env I) (hj : Num W.env J) (hl : Num W.env L') :
    Generator W (fun x ↦ Ladder.raise (node (W.N x) (coarse (W.N x)) (I x) (J x)) (L' x)) := by
  apply Cook.Power.generate (h.coarseNode hi hj) _ (number hl)
  intro x hx
  exact ⟨_,nodeGood (by omega) _ _ _,disk ..⟩

theorem single (h : Cook.Inputs W) (a : Tapes.Present W (Cook.window g))
    (hi : Num W.env I) (hj : Num W.env J) (hr : Num W.env R) (hl : Num W.env L')
    (hu : ∀ x, R x < terms g) (b : Bool) :
    Generator W (fun x ↦ component (W.N x) g (I x) (J x) b (R x) (L' x)) := by
  have hm := Canopy.multiplierAt hl hr (fun x ↦ (hu x).le) b
  have ha : Generator W (fun x ↦ Digits.limit
      (Digits.num (multiplier b (L' x) (R x))) (magnitude (W.N x) (terms g))) :=
    ⟨number ((h.root.add (Num.const 1)).pow (terms g+1)),(Generator.num (number hm)).eval⟩
  have hw : Generator W (fun x ↦ fromTable
      (weightsAt (W.N x) (terms g) (Cook.panelBits g (W.N x))) (L' x)) :=
    ⟨Num.const 1,fun _ _ ↦ ⟨scalar (Cook.windowValue a hl),Z.const 0⟩⟩
  exact ha.mul (hw.mul (power h hi hj (hl.sub hr)))

theorem item (h : Cook.Inputs W) (a : Tapes.Present W (Cook.window g))
    (hi : Num W.env I) (hj : Num W.env J) (hr : Num W.env R) (hl : Num W.env L')
    (hu : ∀ x, R x < terms g) (b : Bool) :
    V (SeriesWork.env W) (fun x ↦ word (W.N x) g (I x) (J x) b (R x) (L' x)) := by
  have ht := (Scale.unitOfLinear (h.coarseDigits g) (Cook.panelLinear g)).add (Scale.unitOfExtra h.root)
  exact (single h a hi hj hr hl hu b).eval _ (scalar ht.val)

end Coarse
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
