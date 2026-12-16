import FastPrepNodePrec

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

open RadialNode
variable {t' : α → ℕ}

theorem wave (h : Data W t' s' m') (hi : Num W.env i') :
    V (env W) (fun x ↦ useWave (W.N x) (s' x) (m' x) (Single.bits (i' x) (work (W.N x)))
      (i' x) (need (W.N x) (work (W.N x))) (RadialNode.cache (W.N x) (work (W.N x)))) := by
  have a := get h.toGrid h.large hi
  have u := needUnit h.toGrid
  have f : Generator W (fun x ↦ Single.frozen (need (W.N x) (work (W.N x)))
      (saved (W.N x) (i' x))) := ⟨Num.const 1,Approx.frozen a u⟩
  have b := phase (number h.denominator) (number ((h.numerator.mul hi).mod h.denominator))
    h.positive
  exact (f.mul b).eval _ (scale h.input hi).needed

theorem single (h : Data W t' s' m') (hi : Num W.env i') (w : Bool) :
    V (env W) (fun x ↦ directSingle (W.N x) (s' x) (m' x) (Single.bits (i' x) (work (W.N x)))
      (i' x) (need (W.N x) (work (W.N x))) (RadialNode.cache (W.N x) (work (W.N x))) w) := by
  have c := scale h.input hi
  have e := ((number hi).val.equal (Z.const 0)).eq
    (g := fun x ↦ if i' x = 0 then 1 else 0) (fun x ↦ by simp)
  exact V.select e (V.const 0) ((c.kernel (wave h hi) w) _ c.unit)

theorem one (h : Data W t' s' m') (hi : Num W.env i') (w p : Bool) :
    F (env W) (fun x ↦ directOne (RadialNode.cache (W.N x) (work (W.N x)))
      (W.N x) (s' x) (m' x) (work (W.N x)) (i' x) w p) :=
  (h.rat.slow.toGrid.weight (number hi) p).out.product
    (F.dyadic (single h hi w) (scale h.input hi).unit.val)

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
