import FastCyclicTables
namespace Rectangles.Analysis.Digits.Fast.CyclicRow
open Line Line.Fixed Safe Far Finset 
open Nodal (orders)
open scoped ComplexConjugate IntermediateField
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
variable {N n i j k d b m a : ℕ}

open Transfer
def build (N d : ℕ) :=
  tables (Nodal.stepsFor (Catalogue.bitsQ Catalogue.columns)+1) N d Catalogue.orderEq

theorem buildEq (N : ℕ) (hd : d = 1 ∨ d = 2) : build N d = Series.model N d := by
  have hh (n : ℕ) (e : n = orders) : tables n N d e = Series.model N d := by
    subst n
    exact tablesEq N hd
  exact hh _ _

def run (d N b c : ℕ) (R : ReadZ) (w p : Bool) (cache : Cache)
    (u : Fin orders → VecZ) (r : Batch.Requests d) :=
  Direction.run d N b c R w p cache (build N 1) (build N 2) u r

theorem runEq (N b c : ℕ) (R : ReadZ) (w p : Bool) (cache : Cache)
    (u : Fin orders → VecZ) (r : Batch.Requests d) :
    run d N b c R w p cache u r =
    Direction.run d N b c R w p cache (Series.model N 1) (Series.model N 2) u r := by
  rw [run,buildEq N (Or.inl rfl),buildEq N (Or.inr rfl)]

theorem runSpec {R : ReadZ} (hn : 2^32 ≤ N) (hR : Line.precise N (reader b R))
    (w p : Bool) (r : Batch.Requests d) (i : Fin d) (hs : (r i).s < grid N) (hr : (r i).r ≤ N.sqrt)
    (c : ℕ) :
    let t := r i
    let x := Batch.atIdx (run d N b (c+7) R w p (integerAll N w) (Regular.samples N w) r) i
    ‖Series.val x - Safe.sums (balanced N) (Far.targetRow N t.s w p) t.l t.r‖ ≤
      8*wideTol N t.s + stepSize c := by
  simp only [runEq]
  exact Direction.runSpec hn hR w p r i hs hr c

