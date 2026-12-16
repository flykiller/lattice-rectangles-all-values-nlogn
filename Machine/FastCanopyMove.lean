import FastCanopySeries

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
namespace Fine
open Panel
variable {g : ℕ} {I J R : α → ℕ}

def value (N g i j : ℕ) (b : Bool) (r : ℕ) :=
  (moveCode N g (Cook.panelBits g N) (Coarse.source N g) i j b r).eval (Cook.bankBits g N)

theorem parent (h : Cook.Inputs W) (hi : Num W.env I) :
    Num W.env (fun x ↦ ancestor (W.N x) (I x)) :=
  (hi.mul h.fineStride).div h.coarseStride

theorem arcParent (h : Cook.Inputs W) (hi : Num W.env I) :
    Num W.env (fun x ↦ arcAncestor (W.N x) (I x)) :=
  (hi.mul h.fineArc).div h.coarseArc

theorem difference (h : Cook.Inputs W) (hi : Num W.env I) (hj : Num W.env J) :
    Generator W (fun x ↦ delta (W.N x) (I x) (J x)) :=
  Slow.level ((h.fineNode hi hj).sub (h.coarseNode (parent h hi) (arcParent h hj))) (Num.const 1)

theorem load (h : Cook.Inputs W) (a : Tapes.Present W (Coarse.result g))
    (hi : Num W.env I) (hj : Num W.env J) (b : Bool) (k : ℕ) :
    Generator W (fun x ↦ parentDigit (W.N x) g (Cook.panelBits g (W.N x))
      (Coarse.source (W.N x) g) (I x) (J x) b k) := by
  have ht := Scale.unitOfLinear (h.coarseDigits g) (Cook.panelLinear g)
  have he := Panel.fetch (A:=fun x ↦ Coarse.source (W.N x) g)
    (Packed.view a) (parent h hi) (arcParent h hj) b (Num.const k)
  exact Slow.level (Slow.frozen ht he) (number (h.amplitude g))

theorem move (h : Cook.Inputs W) (a : Tapes.Present W (Coarse.result g))
    (hi : Num W.env I) (hj : Num W.env J) (b : Bool) (r k : ℕ) :
    Generator W (fun x ↦ moveTerm (W.N x) g (Cook.panelBits g (W.N x))
      (Coarse.source (W.N x) g) (I x) (J x) b r k) := by
  have hb : Generator W (fun _ ↦ Panel.binom g r k) :=
    Slow.level (Generator.num (Num.const ((r+k).choose r))) (Num.const (2^terms g))
  exact hb.mul ((load h a hi hj b (r+k)).mul (Slow.pow (difference h hi hj) k))

theorem single (h : Cook.Inputs W) (a : Tapes.Present W (Coarse.result g))
    (hi : Num W.env I) (hj : Num W.env J) (b : Bool) (r : ℕ) :
    V (SeriesWork.env W) (fun x ↦ value (W.N x) g (I x) (J x) b r) := by
  have he := Slow.sum (k:=terms g-r)
    (a:=fun x ↦ moveTerm (W.N x) g (Cook.panelBits g (W.N x))
      (Coarse.source (W.N x) g) (I x) (J x) b r) (fun k _ ↦ move h a hi hj b r k)
  have ht := Scale.unitOfLinear (h.bankDigits g) (Cook.bankLinear g)
  exact he.eval _ (scalar ht.val)

theorem choose (h : Cook.Inputs W) (a : Tapes.Present W (Coarse.result g))
    (hi : Num W.env I) (hj : Num W.env J) (hr : Num W.env R)
    (hu : ∀ x, R x < shorter g) (b : Bool) :
    V (SeriesWork.env W) (fun x ↦ value (W.N x) g (I x) (J x) b (R x)) :=
  selectVec (f:=fun x ↦ value (W.N x) g (I x) (J x) b) (number hr)
    (fun x ↦ (hu x).le) (single h a hi hj b)

end Fine
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
