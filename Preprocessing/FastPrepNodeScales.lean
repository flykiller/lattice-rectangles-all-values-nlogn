import FastPrepNodeRatio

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

theorem twice {z : α → Digits.Code} (h : Generator W z) (hb : Shift (env W) n) :
    Scales (env W) (fun x ↦ Center.twice (z x) (n x)) := by
  have g := extraShift ((h.bound.add h.bound).add (Num.const 1))
  have a := hb.add g
  have hv := h.eval _ a
  exact ⟨hv.shrink g.val,(hv.mul hv).shrink (g.add a).val⟩

theorem size (h : Rational (env W) n s' m') :
    Num (env W) (fun x ↦ Center.size (n x) (m' x)) :=
  ((Num.const 9).mul h.grid).mul h.den

theorem scalars (h : Rational (env W) n s' m') (a : Shift (env W) a') :
    Scales (env W) (fun x ↦ Center.prepare (n x) (m' x) (a' x)) := by
  have t := (Generator.num (size h)).mul
    (((Generator.num (Num.const 2)).mul (Generator.pi W)).inv (Num.const 1))
  exact twice t (a.add (Shift.const 2))

theorem factor (h : Rational (env W) n s' m') (a : Shift (env W) a') :
    B (env W) (fun x ↦ scaleQ (n x) (m' x) (a' x)) := by
  have t := ((Generator.num (Num.const 2)).mul (Generator.pi W)).divide (size h)
  exact ⟨F.ratio (t.eval _ a) a.val (Num.const 1),Num.const 8⟩

theorem slowColumns {z : α → Series.Tail} (h : TwoColumns W.env h' z) :
    TwoColumns (env W) h' z :=
  ⟨fun i ↦ vector (h.plain i),fun i ↦ vector (h.weighted i)⟩

theorem slowFraction {z : α → Series.Fraction} (h : F W.env z) : F (env W) z :=
  ⟨scalar h.re,scalar h.im,scalar h.den⟩

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
