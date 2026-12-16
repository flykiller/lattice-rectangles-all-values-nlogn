import FastLeafOnline
namespace Rectangles.Analysis.Digits.Fast.LeafPath
open Line Line.Fixed Safe Far Level Transfer
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

open LeafBank (material)
open Online (standard prepareAt)
attribute [local irreducible] LeafBank.material

def prepare (N b : ℕ) (R : ReadZ) (w p : Bool) (u : Fin orders → VecZ) :=
  Online.prepare N b R w p (material N w) u

theorem readEq (N b : ℕ) (R : ReadZ) (w p : Bool) (s l r : ℕ) :
    (readInterval N s Build.Q orders (computedTree N b R w p) l r).data =
      (readInterval N s Build.Q orders (LeafPath.model N b R w p) l r).data := by
  rw [LeafPath.computedTree,Direction.intervalEq]
  have hb : Direction.store N Box.angles = Box.model N := Catalogue.bankEq N
  rw [hb]
  rfl

theorem assembleEq (m n q : ℕ) (hm : m = matrixBits) (hn : n = orders) (hq : q = Build.Q)
    (N b c : ℕ) (R : ReadZ) (w p : Bool) :
    Online.assemble m n q N b c (Fin.cast hn) R w p (material N w) (Regular.samples N w) =
    standard N c w p (computedTree N b R w p) (standardRows N (denominator N) (c+1)) := by
  subst m n q
  simp only [Online.assemble,Direction.computedEq,Catalogue.makeLineEq,Catalogue.widthEq,
    Catalogue.rowWidthEq,Catalogue.sampleWidthEq,CyclicRow.buildEq N (Or.inl rfl : 1=1 ∨ 1=2),
    CyclicRow.buildEq N (Or.inr rfl : 2=1 ∨ 2=2)]
  rfl

theorem prepareEq (N b c : ℕ) (R : ReadZ) (w p : Bool) :
    prepareAt N b c R w p (material N w) (Regular.samples N w) =
    standard N (c+7) w p (computedTree N b R w p)
      (standardRows N (denominator N) (c+7+1)) := by
  have hq : 6*(Nodal.stepsFor (Catalogue.bitsQ Catalogue.columns)+1) = Build.Q := by rw [Catalogue.bitsEq]
  exact LeafPath.assembleEq _ _ _ Catalogue.bitsEq Catalogue.orderEq hq N b (c+7) R w p

-- No request or maximum over requests is an argument to prepareAt.
theorem queryAtSpec {R : ReadZ} (hn : 2^32 ≤ N) (hR : Line.precise N (reader b R))
    (w p : Bool) (c : ℕ) :
    let S := prepareAt N b c R w p (material N w) (Regular.samples N w)
    ∀ s l r : ℕ, s < grid N → r ≤ N.sqrt →
      ‖Series.val (Online.query S s l r) - Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤
        8*wideTol N s + stepSize c := by
  rw [LeafPath.prepareEq]
  intro S s l r hs hr
  refine (LeafPath.installSpec hn hs hr hR w p (c+7) _ (LeafPath.readEq N b R w p s l r)).trans
    (add_le_add le_rfl ?_)
  rw [show stepSize (c+7) = stepSize c/128 by
    unfold stepSize; rw [pow_add]; norm_num; ring]
  linarith [small c]

theorem querySpec {R : ReadZ} (hn : 2^32 ≤ N) (hR : Line.precise N (reader b R))
    (w p : Bool) :
    let S := LeafPath.prepare N b R w p (Regular.samples N w)
    ∀ s l r : ℕ, s < grid N → r ≤ N.sqrt →
      ‖Series.val (Online.query S s l r) - Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤
        8*wideTol N s + stepSize (coeffBits N) :=
  LeafPath.queryAtSpec hn hR w p (coeffBits N)
