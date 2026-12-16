import FastCanopyFractions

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
namespace Active
open Panel
variable {g : ℕ} {S J : α → ℕ}
variable {u v : α → Digits.Code}

theorem geom (h : Cook.Inputs W) (a : Wire W u) :
    Wire W (fun x ↦ Digits.geomAt (W.N x/16) (u x)) :=
  a.mul (((Wire.num (Num.const 1)).sub a).inv (h.input.div (Num.const 16)))

theorem moment (h : Cook.Inputs W) (a : Wire W u) :
    Wire W (fun x ↦ Digits.momentAt (W.N x/16) (u x)) :=
  (geom h a).mul (((Wire.num (Num.const 1)).sub a).inv (h.input.div (Num.const 16)))

theorem atPoint (h : Cook.Inputs W) (a : Fine.Ready W g) (hs : Num W.env S) (hj : Num W.env J) :
    Wire W (fun x ↦ Signal.point (W.N x) g (Fine.cache (W.N x) g).bank (S x) (J x)) :=
  Panel.pointWire a.view.1 h.input hj (hs.mul hj) (h.storedUnit g)

theorem window (h : Cook.Inputs W) (a : Fine.Ready W g) (hs : Num W.env S) (hj : Num W.env J)
    (b : Bool) : Wire W (fun x ↦ Signal.window (W.N x) g (Panel.solve (W.N x) g (S x) (J x)) b) := by
  obtain ⟨hl,hr⟩ := Fine.read h a hs hj
  cases b
  · exact (Wire.frozen (h.workUnit g) hl).level (Num.const 1)
  · exact (Wire.frozen (h.workUnit g) hr).level h.root

theorem multiplier (h : Cook.Inputs W) (a : Fine.Ready W g) (hs : Num W.env S) (hj : Num W.env J)
    (b : Bool) :
    Wire W (fun x ↦ Signal.multiplierAt (W.N x) g (Fine.cache (W.N x) g) (S x) (J x) b) := by
  have hx := atPoint h a hs hj
  have hy := atPoint h a hs (hj.mul h.root)
  have hw := window h a hs hj false
  have hv := window h a hs hj true
  have ha := geom h hx
  cases b
  · exact hy.mul (hw.mul ha)
  · exact hy.mul ((hw.mul (((Wire.num h.root).mul ha).add (moment h hx))).add (hv.mul ha))

end Active
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
