import FastCanopyAsk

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
namespace Lookup
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Transfer.line
  LeafBank.material RadialNode.nodes Radial.points RegData.sample queryRows queryTree
  RadialNode.prepare Calc.samples Calc.answer
variable {S J A B : α → ℕ}

theorem digit {f : α → Series.Fraction} (h : Cook.Inputs W) (hf : Calc.F W.env f) :
    Panel.Wire W (fun x ↦ Signal.fraction (W.N x) (f x)) := by
  refine ⟨(Num.const 4).mul ((h.input.div (Num.const 16)).pow 2),?_⟩
  intro t ht
  exact ⟨(hf.re.mul ht.val).round hf.den,(hf.im.mul ht.val).round hf.den⟩

theorem cutoff (h : Cook.Inputs W) (hj : Num W.env J) :
    Num W.env (fun x ↦ Signal.cutoff (W.N x).sqrt (J x)) :=
  Num.select (Terms.Flag.le hj h.root).val (hj.sub (Num.const 1)) (Num.const 0)

noncomputable def left (N s j : ℕ) :=
  Signal.fractions N (Signal.first (RadialNode.prepare N) N.sqrt s j)

noncomputable def right (N s j : ℕ) :=
  Signal.fractions N (Signal.second (RadialNode.prepare N) N.sqrt s j)

theorem first (h : Cook.Inputs W) (a : Tapes.Present W Assembly.whole)
    (hs : Num W.env S) (hj : Num W.env J) (w p : Bool) :
    Panel.Wire W (fun x ↦ left (W.N x) (S x) (J x) w p) :=
  digit h (ask a hs (Num.const 1) (cutoff h hj) w p)

theorem second (h : Cook.Inputs W) (a : Tapes.Present W Assembly.whole)
    (hs : Num W.env S) (hj : Num W.env J) (w p : Bool) :
    Panel.Wire W (fun x ↦ right (W.N x) (S x) (J x) w p) :=
  digit h (ask a hs ((Num.const 1).max (hj.sub h.root))
    ((hj.sub (Num.const 1)).div (Num.const 2)) w p)

end Lookup
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
