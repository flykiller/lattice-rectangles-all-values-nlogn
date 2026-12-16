import FastDirectionBatch
import FastDirectionCost
namespace Rectangles.Analysis.Digits.Fast.Direction
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}

open Build
variable {d D l r e : ℕ}

open Level Transfer

def run (d N b c : ℕ) (R : ReadZ) (w p : Bool) (cache : Cache)
    (first second : Series.Tables) (u : Fin orders → VecZ) (r : Batch.Requests d) :=
  Catalogue.run d N b c R computed w p cache first second u r

theorem fromEq (m n q : ℕ) (hn : n = orders) (hq : q = Build.Q)
    (R : ReadZ) (w p : Bool) (cache : Cache) (first second : Series.Tables)
    (u : Fin orders → VecZ) (r : Batch.Requests d) :
    Catalogue.fromTables d m n q N b c (Fin.cast hn) (Catalogue.makeLine Catalogue.columns)
      R table w p cache first second u r =
    Catalogue.fromTables d m n q N b c (Fin.cast hn) (Catalogue.makeLine Catalogue.columns)
      R Box.angles w p cache first second u r := by
  subst n q
  have he (f : ℕ → ℕ → Array VecZ) :
      Catalogue.bank orders Build.Q (Words.boxBits N) N f = store N f := rfl
  simp only [Catalogue.fromTables,Catalogue.widthEq,he,Batch.run,collectEq]

theorem runEq (N b c : ℕ) (R : ReadZ) (w p : Bool) (cache : Cache)
    (first second : Series.Tables) (u : Fin orders → VecZ) (r : Batch.Requests d) :
    run d N b c R w p cache first second u r =
    Catalogue.run d N b c R Box.angles w p cache first second u r := by
  rw [run,computedEq]
  have hq : 6*(Nodal.stepsFor (Catalogue.bitsQ Catalogue.columns)+1) = Build.Q := by rw [Catalogue.bitsEq]
  exact fromEq _ _ _ Catalogue.orderEq hq R w p cache first second u r

theorem runSpec {R : ReadZ} (hn : 2^32 ≤ N) (hR : Line.precise N (reader b R))
    (w p : Bool) (r : Batch.Requests d) (i : Fin d) (hs : (r i).s < grid N) (hr : (r i).r ≤ N.sqrt)
    (c : ℕ) :
    let t := r i
    let x := Batch.atIdx (run d N b (c+7) R w p (integerAll N w)
      (Series.model N 1) (Series.model N 2) (Regular.samples N w) r) i
    ‖Series.val x - Safe.sums (balanced N) (Far.targetRow N t.s w p) t.l t.r‖ ≤
      8*wideTol N t.s + stepSize c := by
  simp only [runEq]
  exact Catalogue.runSpec hn hR w p r i hs hr c

theorem storageBound (hn : 2^32 ≤ N) :
    (∑ z ∈ shapeCodes N, (computed (2^z.1) (2^z.2)).size) ≤ 19300000*N := by
  refine le_trans ?_ (workBound hn)
  unfold work
  apply sum_le_sum
  intro z _
  simp only [computed,Direction.prepare,List.size_toArray]
  exact Nat.le_add_left _ _
