import FastCatalogWidth
import FastCatalogBits
import FastCatalogMatrix
namespace Rectangles.Analysis.Digits.Fast.Catalogue
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}


open Level Transfer
variable {d : ℕ}


def fromTables (d m n q N b c : ℕ) (h : Fin n → Fin orders)
    (A : ℕ → Weights) (R : ReadZ) (dirs : ℕ → ℕ → Array VecZ)
    (w p : Bool) (cache : Cache) (first second : Series.Tables) (u : Fin orders → VecZ)
    (r : Batch.Requests d) :=
  let v := width n q N
  let B := bank n q v N dirs
  let j := coeffBits N + 2
  let L := Level.make N B (Level.build A b j N w p R) cache
  let rows : RowTables := ⟨first,second,makePowers N n,Center.init N (denominator N) (c+1)⟩
  Batch.run d n q N c j (rowWidth n N) (leafWidth m n N) (sampleWidth n N) v h
    w p L rows (u ∘ h) r

-- Cast only the index proof. The noncomputable order is never evaluated by the code.
def orderIndex (i : Fin (Nodal.stepsFor (bitsQ columns)+1)) : Fin orders :=
  ⟨i.val,orderEq ▸ i.isLt⟩

theorem orderIndexEq : orderIndex = Fin.cast orderEq := rfl

def run (d N b c : ℕ) (R : ReadZ) (dirs : ℕ → ℕ → Array VecZ)
    (w p : Bool) (cache : Cache) (first second : Series.Tables) (u : Fin orders → VecZ)
    (r : Batch.Requests d) :=
  let m := bitsQ columns
  fromTables d m (Nodal.stepsFor m+1) (6*(Nodal.stepsFor m+1)) N b c orderIndex (makeLine columns)
    R dirs w p cache first second u r

theorem fromEq (m n q : ℕ) (hm : m = matrixBits) (hn : n = orders) (hq : q = Build.Q)
    (R : ReadZ) (w p : Bool) (r : Batch.Requests d) :
    fromTables d m n q N b c (Fin.cast hn) (makeLine columns) R Box.angles w p (integerAll N w)
      (Series.model N 1) (Series.model N 2) (Regular.samples N w) r =
      Batch.standard N b c w p R r := by
  subst m n q
  have hb : bank orders Build.Q (Words.boxBits N) N Box.angles = Box.model N := bankEq N
  simp only [fromTables,makeLineEq,widthEq,hb,rowWidthEq,sampleWidthEq]
  rfl

theorem runEq (N b c : ℕ) (R : ReadZ) (w p : Bool) (r : Batch.Requests d) :
    run d N b c R Box.angles w p (integerAll N w) (Series.model N 1) (Series.model N 2)
      (Regular.samples N w) r = Batch.standard N b c w p R r := by
  have hq : 6*(Nodal.stepsFor (bitsQ columns)+1) = Build.Q := by rw [bitsEq]
  exact fromEq _ _ _ bitsEq orderEq hq R w p r

theorem runSpec {R : ReadZ} (hn : 2^32 ≤ N) (hR : Line.precise N (reader b R))
    (w p : Bool) (r : Batch.Requests d) (i : Fin d) (hs : (r i).s < grid N) (hr : (r i).r ≤ N.sqrt)
    (c : ℕ) :
    let t := r i
    let x := Batch.atIdx (run d N b (c+7) R Box.angles w p (integerAll N w)
      (Series.model N 1) (Series.model N 2) (Regular.samples N w) r) i
    ‖Series.val x - Safe.sums (balanced N) (Far.targetRow N t.s w p) t.l t.r‖ ≤
      8*wideTol N t.s + stepSize c := by
  simp only [runEq]
  exact Batch.batchSpec hn hR w p r i hs hr c
