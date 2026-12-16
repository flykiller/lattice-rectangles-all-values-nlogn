import FastPrepNodePoly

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

theorem row (g : Rational (env W) n s' m') (l : LineData (env W) R)
    (b : Shift (env W) b') (c : Shift (env W) c') (e : Shift (env W) e'')
    (v : RowSource (env W) h' A) (hv : ∀ i, V (env W) (fun x ↦ u' x i)) (w p : Bool) :
    F (env W) (fun x ↦ NodeEval.rowQ k h' (n x) (s' x) (m' x) (b' x)
      (c' x) (e'' x) w p (R x) (A x) (u' x)) := by
  have work := combined (u' := u') g l (Shift.const 0) b c e v hv w p
  have d := work.cap.eq (fun x ↦ NodeEval.combinedCap k h' (n x) (s' x) (m' x) 0 (b' x)
    (c' x) (e'' x) w p (R x) (A x) (u' x))
  exact (combined (u' := u') g l (c.add (extraShift d)) b c e v hv w p).out

theorem samples (h : Num W.env W.N) (w : Bool) (i : Fin orders) :
    V (env W) (fun x ↦ RegData.vector (W.N x) w i) := by
  apply (Samples.values h w i).eq
  intro x
  rw [samplesMatch]

theorem rowUnit (g : Cubes.Grid W) :
    Shift (env W) (fun x ↦ Catalogue.rowWidth orders (W.N x)) := by
  simp only [Catalogue.rowWidthEq]
  exact move (Scale.scalars g.input g.root).1

theorem sampleUnit (g : Cubes.Grid W) :
    Shift (env W) (fun x ↦ Catalogue.sampleWidth orders (W.N x)) :=
  move (Scale.scalars g.input g.root).2.2.2

theorem fullRow (g : Data W t' s' m') (l : LineData W.env R)
    (v : Codec.rowTables.view W (fun x ↦ queryRows (W.N x))) (w p : Bool) :
    F (env W) (fun x ↦ NodeEval.rowQ orders id (W.N x) (s' x) (m' x)
      (Catalogue.rowWidth orders (W.N x)) (work (W.N x)) (Catalogue.sampleWidth orders (W.N x))
      w p (R x) (NodeEval.rowData orders (W.N x) (s' x) (m' x) (work (W.N x)) p (R x)
        (NodeEval.rows orders (W.N x))) (RegData.vector (W.N x) w)) :=
  row (u' := fun x ↦ RegData.vector (W.N x) w) g.rat.slow (slowLine l) (rowUnit g.toGrid)
    (workUnit g.input) (sampleUnit g.toGrid) (readRow g l v p) (samples g.input w) w p

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
