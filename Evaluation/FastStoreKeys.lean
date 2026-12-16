import FastStoreBlock

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

namespace BSize
open Codec Cells.Calc
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt
open Line.Build
attribute [local irreducible] Words.boxBits Words.boxSigned
  Catalogue.weights Catalogue.arrange Direction.store Direction.table LeafPath.computedTree
  WidthProof.factor
variable {z : Build.Shape} {x : Build.Key} {c : OrderCode} {a b n q : ℕ} {u : Box.Block}

variable {M : ℕ}

theorem axisIn {r : ℕ} {f : ℤ → α} (e : α) (h : ∀ i ∈ axisZ r, Enclosed B (d.pack (f i))) :
    Enclosed (axisCost r B) ((d.array e).pack (axisStore r f)) := by
  unfold axisStore
  apply tabulate
  intro i
  apply h
  rw [axisZ,Finset.mem_Icc]
  omega

def planeCost (N M B : ℕ) :=
  axisCost (wideRealZ * Line.rad N^2 * fineZ N)
    (axisCost (wideZ M * (precision N+1) * fineZ N) B)

theorem planeWidth {f : ℕ → ℕ} (h : LogWidth f) (M : ℕ) :
    LogWidth (fun N ↦ planeCost N M (f N)) := by
  have hw := LogWidth.fixed (wideZ M)
  have hc : LogWidth fineZ := scale
  exact axisWidth (((LogWidth.fixed wideRealZ).mul (LogWidth.radius.pow 2)).mul hc)
    (axisWidth ((hw.mul (LogWidth.bitCount.add (LogWidth.fixed 1))).mul hc) h)

theorem planeIn {f : VecZ → α} (e : α)
    (h : ∀ i ∈ alphabetZ N M, Enclosed B (d.pack (f i))) :
    Enclosed (planeCost N M B) ((d.plane e).pack (writePlane N M f)) := by
  unfold Codec.plane writePlane
  apply axisIn
  intro i hi
  apply axisIn
  intro j hj
  exact h (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)

theorem keys {f : Build.Key → α} (e : α)
    (h : ∀ i ∈ keysZ N M, Enclosed B (d.pack (f i))) :
    Enclosed (planeCost N M (planeCost N M B))
      (((d.plane e).plane #[]).pack (writeKeys N M f)) := by
  unfold writeKeys
  apply planeIn
  intro i hi
  apply planeIn
  intro j hj
  exact h (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
