import FastCalcFactory
import FastCalcCertified

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open RegularCount
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Transfer.line
  Regular.build Fields.build RadialNode.prepare RadialNode.nodes
  nodeSamples rotationDigits queryTree queryRows answer samples

variable {N s l r : α → ℕ} {w p : Bool}

theorem adjustments (t : ∀ w p, Measured E N s w p) :
    ComputesExtra E (fun x ↦ turnBound (N x)) ∧
    (∀ w, ComputesExtra E (fun x ↦ regBoundAt (N x) w)) ∧
    (∀ w p, ComputesExtra E (fun x ↦ fldBoundAt (N x) w p)) ∧
    ComputesExtra E (fun x ↦ sizeAt (N x)+sizeAt (N x)+1) ∧
    ComputesExtra E (fun x ↦ sizeAt (N x)+1+1) :=
  ⟨(t false false).programs.1,fun w ↦ (t w false).programs.2.1,
    fun w p ↦ (t w p).programs.2.2,(t false false).grid.center.guards⟩

/-- Source fields exposed to a query, before any coefficients of the
    regular and field banks or any final sums have been formed. -/
structure Sources (E : α → ι → ℤ) (N s l r : α → ℕ) : Prop where
  grid : Grid E N s
  start : Num E l
  stop : Num E r
  seeds : ∀ w p, Seeds E N w p
  high : ∀ w p, Endpoint E id Build.Q N s (fun x ↦ Radial.points (N x))
    (fun x ↦ (samples (N x) (s x) (l x) (r x) w p).1)
  low : ∀ w p, Endpoint E id Build.Q N s (fun x ↦ Radial.points (N x))
    (fun x ↦ (samples (N x) (s x) (l x) (r x) w p).2)

theorem Sources.loaded (d : Sources E N s l r) (w p : Bool) : Loaded E N s l r w p :=
  ⟨(d.seeds w p).tables d.grid,d.start,d.stop,d.high w p,d.low w p⟩

theorem Sources.formulas (d : Sources E N s l r) :
    Outputs E (fun x ↦ twenty (answer (N x) (s x) (l x) (r x))) :=
  directOutputs d.loaded

theorem Sources.verified (d : Sources E N s l r) :
    ∃ fs : List (Formula ι), ∀ x, Batch.valid (E x) fs ∧
      fs.map (Formula.eval (E x)) = twenty (answer (N x) (s x) (l x) (r x)) ∧
      (2^32 ≤ N x → s x < Rectangles.Analysis.grid (N x) → 1 ≤ l x → r x ≤ (N x).sqrt →
        ∀ w, 0 < w → ∀ (T : Mem w) k, Batch.results T k (fs.map (Formula.eval (E x))) →
          ∀ st : State w, (∀ i < 20, st.mem i = T (k+i)) →
            T06.accurate 1 (N x) (s x) (l x) (r x) st) :=
  certified d.loaded

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
