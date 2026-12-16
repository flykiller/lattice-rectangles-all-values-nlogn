import FastPrepPowerRows

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 130000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


namespace CenterValues

theorem twice (h : Generator W u') (hb : Shift (env W) n) :
    Frame.Values W (fun x ↦ Codec.scalars.pack (Center.twice (u' x) (n x))) := by
  have g := extraShift ((h.bound.add h.bound).add (Num.const 1))
  have a := hb.add g
  have hv := h.eval _ a
  exact (Frame.Values.vector (hv.shrink g.val)).join
    (Frame.Values.vector ((hv.mul hv).shrink (g.add a).val))

theorem base (h : Num W.env W.N) :
    Generator W (fun x ↦ Center.base (Center.size (W.N x) (Level.denominator (W.N x)))) :=
  (Generator.num (number (Scale.centerSize h))).mul
    (((Generator.num (Num.const 2)).mul (Generator.pi W)).inv (Num.const 1))

theorem weights (h : Num W.env W.N) :
    Frame.Values W (fun x ↦ Codec.scalars.pack (queryRows (W.N x)).kernel.weights) := by
  have a : Shift (env W) (fun x ↦ coeffBits (W.N x)) := scalar (Scale.coeffUnit h).val
  apply (twice (base h) (((a.add (Shift.const 7)).add (Shift.const 1)).add (Shift.const 2))).via
  intro x
  simp only [queryRows,InterpWidth.tables,Center.init,Center.constants,Center.setupEq,Center.prepare]

theorem width : Frame.FixedWidth Codec.scalars 5 :=
  (Frame.FixedWidth.vec.pair Frame.FixedWidth.vec).via _

end CenterValues
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
