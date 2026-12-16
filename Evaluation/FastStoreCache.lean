import FastStoreLeafCells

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
open LeafBank
attribute [local irreducible] LeafBank.material LeafBank.stored LeafBank.values WidthProof.factor
variable {P : LeafKey} {w p : Bool}

def axisCost (r B : ℕ) := Enclosed.cost (2*r+1) B

theorem axisWidth {r b : ℕ → ℕ} (hr : LogWidth r) (hb : LogWidth b) :
    LogWidth (fun N ↦ axisCost (r N) (b N)) :=
  cost (((LogWidth.fixed 2).mul hr).add (LogWidth.fixed 1)) hb

theorem axis {r : ℕ} {f : ℤ → α} (z : α) (h : ∀ i, Enclosed B (d.pack (f i))) :
    Enclosed (axisCost r B) ((d.array z).pack (axisStore r f)) := by
  unfold axisStore
  apply tabulate
  exact fun _ ↦ h _

theorem cache (w : Bool) : Family Codec.cache (fun N ↦ LeafBank.material N w) := by
  have ha := (LogWidth.fixed 8193).mul (LogWidth.radius.pow 3)
  have hc := (LogWidth.fixed 16385).mul (LogWidth.radius.pow 5)
  refine ⟨_,axisWidth ha (axisWidth (LogWidth.fixed 16385) (axisWidth hc leafCostWidth)),
    fun N hn ↦ ?_⟩
  simp only [LeafBank.material,LeafBank.build,Catalogue.bitsEq,LeafBank.cache,LeafBank.phaseEq]
  unfold Codec.cache Codec.plane
  apply axis
  intro a
  apply axis
  intro b
  apply axis
  intro c
  simpa only [LeafBank.stored,LeafBank.values] using! leaf hn w ((a,b),(c,Short.vertical N (Short.width N)))

theorem tails (w p : Bool) :
    Family Codec.cache (fun N ↦ (queryTree w p N).tails) := by
  simp only [queryTree,LeafPath.computedTree,Level.make]
  exact cache w

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
