import FastPrepNodePacket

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

open Series NodeEval
variable {t' : α → ℕ} {R : α → Row} {S : α → Center.Scales} {T : α → Series.Tables}
variable {h' : Fin k → Fin Nodal.orders} {v' : α → Series.Packet}
open Nodal (orders)

theorem inverse (t : Scales E S) (h : Rational E n s' m') (l : LineData E R)
    (a : Shift E a') (d : ℕ) (left : Bool) :
    B E (fun x ↦ inverseQ (n x) (s' x) (m' x) d (a' x) (S x) (R x) left) := by
  have v := h.phase l.step l.delta
  have z := t.ball h.toGrid a.val h.den d
  cases left
  · exact z.product (B.recip (v.component d))
  · exact z.product (B.recip (v.neg.component d))

theorem pole (g : Rational (env W) n s' m') (l : LineData (env W) R)
    (a : Shift (env W) a') (b : Shift (env W) b') (c : Shift (env W) c')
    (d : PacketData (env W) h' v') (q : ℕ) (p : Bool) :
    B (env W) (fun x ↦ packetQ k h' (n x) (s' x) (m' x) q (a' x) (b' x) (c' x) p
      (Interp.prepare k (n x) (a' x)) (R x) (v' x)) := by
  have u : Roots (env W) (fun x ↦ Interp.roots k (a' x)) := fun i ↦ rootValue a i
  have x := g.toGrid.weight (l.index d.atTerm) p
  have y := g.toGrid.slope l p
  have h := d.left.half (bank := fun x ↦ Interp.prepare k (n x) (a' x))
    g.toGrid a.val b.val u d.offset.opposite d.den
    (oppositeHeight d.height) x y.neg
  have j := d.right.half (bank := fun x ↦ Interp.prepare k (n x) (a' x))
    g.toGrid a.val b.val u d.offset d.den d.height x y
  have inv := inverse (scalars g a) g l a q
  exact (((inv true).product h).plus (B.exactZ d.term c.val)).plus ((inv false).product j)

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
