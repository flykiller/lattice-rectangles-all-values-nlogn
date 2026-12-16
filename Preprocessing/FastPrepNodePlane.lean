import FastPrepNodeTail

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

open Series NodeEval Level
variable {t' : α → ℕ} {u' : α → Fin k → VecZ} {A : α → Array AxisData}
open Nodal (orders)

theorem slowPlanes (d : Planes W.env k k' A) : Planes (env W) k k' A :=
  ⟨fun l e i hi j hj ↦ vector (d.poles l e i hi j hj),
    fun l i hi j hj r hr ↦ vector (d.regular l i hi j hj r hr)⟩

theorem frame (h : Rational (env W) n s' m') (a : Shift (env W) a') (c : Chart (env W) C') :
    FrameData (env W) (fun x ↦ frameQ (n x) (s' x) (m' x) (a' x) (C' x)) := by
  have v := h.axis c.a c.j c.A
  have t := (scalars h a).ball h.toGrid a.val h.den 1
  exact ⟨h.toGrid.offset (h.axis c.origin.re c.origin.im (Num.const 1)) v,
    h.toGrid.offset (h.axis c.b c.k c.B) v,
    (factor h a).product (B.vec v),t.product (B.recip v)⟩

theorem fields (h : Grid (env W) n s') (a : Shift (env W) a') (e : Shift (env W) e')
    (hv : ∀ i, V (env W) (fun x ↦ u' x i)) :
    FieldData (env W) k (fun x ↦ Fields.build k (n x) (a' x) (e' x) (u' x)) :=
  fieldBank (v := u') h a.val e.val hv (fun i ↦ rootValue a i) (common h a)
    (scalars ⟨h,h.grid⟩ a)

theorem box (h : Rational (env W) n s' m') (a : Shift (env W) a') (e : Shift (env W) e')
    (b : Shift (env W) b') (c : Chart (env W) C') (d : Planes (env W) k k' A)
    (hv : ∀ i, V (env W) (fun x ↦ u' x i)) (w p : Bool) :
    B (env W) (fun x ↦ boxQ k k' (n x) (s' x) (m' x) (a' x) (b' x) w p
      (C' x) (A x) (Fields.build k (n x) (a' x) (e' x) (u' x))) := by
  have t := fields (u' := u') h.toGrid a e hv
  have z := d.axis b.val (frame h a c) h.toGrid c t w p
  exact ((z 0).plus (z 1)).plus (z 2)

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
