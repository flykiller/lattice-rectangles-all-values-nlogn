import FastPrepNodePole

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

variable {A : α → Level.RowData} {u' : α → Fin k → VecZ} {P' : α → Array ℕ}
variable {e'' : α → ℕ}

theorem common (g : Grid (env W) n s') (a : Shift (env W) a') :
    V (env W) (fun x ↦ (Regular.common (n x)).eval (a' x)) := by
  have t := ((Num.const 9).mul g.grid).mul g.grid
  exact (((Generator.num (Num.const 2)).mul (Generator.pi W)).divide t).eval _ a

theorem poly (g : Rational (env W) n s' m') (l : LineData (env W) R)
    (a : Shift (env W) a') (e : Shift (env W) e'')
    (p : Calc.Powers (env W) k P') (hv : ∀ i, V (env W) (fun x ↦ u' x i)) (b : Bool) :
    B (env W) (fun x ↦ NodeEval.polyQ k (n x) (s' x) (m' x) (a' x) b (R x) (P' x)
      (Regular.build k (n x) (a' x) (e'' x) (u' x))) := by
  have h := Calc.build (v := u') g.toGrid a.val e.val hv (fun i ↦ rootValue a i)
    (common g.toGrid a)
  have f := factor g a
  exact h.series p (f.product (B.vec (g.phase l.start l.base)))
    (f.product (B.vec (g.phase l.step l.delta))) (g.toGrid.weight l.start b) (g.toGrid.slope l b)

theorem combined (g : Rational (env W) n s' m') (l : LineData (env W) R)
    (a : Shift (env W) a') (b : Shift (env W) b') (c : Shift (env W) c')
    (e : Shift (env W) e'') (v : RowSource (env W) h' A)
    (hv : ∀ i, V (env W) (fun x ↦ u' x i)) (w p : Bool) :
    B (env W) (fun x ↦ NodeEval.combined k h' (n x) (s' x) (m' x) (a' x) (b' x)
      (c' x) (e'' x) w p (R x) (A x) (u' x)) := by
  have t := poly (u' := u') g l a e v.powers hv p
  cases w
  · exact (pole g l a b c v.first 1 p).neg.plus t
  · exact (pole g l a b c v.second 2 p).plus t

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
