import FastPrepNodeSample

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 188000
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources
  LeafBank.material Direction.table Direction.store Direction.computed Catalogue.bank Level.prepare
  Direct.bits RadialNode.nodes RegData.vector

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Node
open Cells.Setup.Frame
variable {ι : Type} {E : α → ι → ℤ}
variable {d' e' i' j' s' m' l' r' a' b' c' : α → ℕ} {k' : ℕ}
variable {C' : α → ChartZ}

theorem vector {z : α → VecZ} (h : V W.env z) : V (env W) z :=
  ⟨scalar h.re,scalar h.im⟩

theorem slowGrid (h : Grid W.env n s') : Grid (env W) n s' :=
  ⟨number h.sample,number h.precision,number h.root,number h.grid,number h.radius,number h.width,
    scalar h.fine⟩

theorem slowLine {z : α → Row} (h : LineData W.env z) : LineData (env W) z :=
  ⟨number h.start,number h.step,number h.last,scalar h.base,scalar h.delta⟩

theorem slowChart (h : Chart W.env C') : Chart (env W) C' :=
  ⟨number h.A,number h.B,scalar h.a,scalar h.b,vector h.origin,scalar h.j,scalar h.k⟩

theorem Rational.slow (h : Rational W.env n s' m') : Rational (env W) n s' m' :=
  ⟨slowGrid h.toGrid,number h.den⟩

theorem move (h : Shift W.env n) : Shift (env W) n := scalar h.val

theorem unit (h : Num W.env W.N) :
    Shift (env W) (fun x ↦ Direct.bits (W.N x)) := by
  have t := (Scale.coeffUnit h).add
    (Scale.unitOfLinear (a := precision) (Scale.precisionAt h) BSize.Linear.bit)
  unfold Direct.bits
  exact move (((t.add (Shift.const (Catalogue.bitsQ Catalogue.columns))).add
    (Shift.const 2)).add (Shift.const 2))

def work (N : ℕ) := Direct.bits N+7

theorem workUnit (h : Num W.env W.N) : Shift (env W) (fun x ↦ work (W.N x)) :=
  (unit h).add (Shift.const 7)

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
