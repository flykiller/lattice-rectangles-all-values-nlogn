import FastPrepNodePlane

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

theorem block (h : Rational (env W) n s' m') (a : Shift (env W) a') (e : Shift (env W) e')
    (b : Shift (env W) b') (c : Chart (env W) C') (d : Planes (env W) k k' A)
    (hv : ∀ i, V (env W) (fun x ↦ u' x i)) (w p : Bool) :
    F (env W) (fun x ↦ blockQ k k' (n x) (s' x) (m' x) (a' x) (e' x) (b' x)
      w p (C' x) (A x) (u' x)) := by
  have t := box (u' := u') h (Shift.const 0) e b c d hv w p
  have s := t.cap.eq (fun x ↦ boxQCap k k' (n x) (s' x) (m' x) 0 (b' x) (e' x)
    w p (C' x) (A x) (u' x))
  exact (box (u' := u') h (a.add (extraShift s)) e b c d hv w p).out

theorem fullBox (g : Data W t' s' m') (c : Chart W.env C')
    (v : Planes W.env orders Build.Q A) (w p : Bool) :
    F (env W) (fun x ↦ blockQ orders Build.Q (W.N x) (s' x) (m' x) (work (W.N x))
      (Catalogue.sampleWidth orders (W.N x)) (Catalogue.width orders Build.Q (W.N x))
      w p (C' x) (A x) (RegData.vector (W.N x) w)) :=
  block (u' := fun x ↦ RegData.vector (W.N x) w) g.rat.slow (workUnit g.input)
    (sampleUnit g.toGrid) (move (Scale.scalars g.input g.root).2.2.1) (slowChart c)
    (slowPlanes v) (samples g.input w) w p

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
