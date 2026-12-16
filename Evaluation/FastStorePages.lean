import FastStoreOrders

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

noncomputable def pageCost (N : ℕ) :=
  planeCost N globalCap (planeCost N globalCap (rowsCost N))

theorem pageWidth : LogWidth pageCost :=
  planeWidth (planeWidth rowsWidth globalCap) globalCap

theorem page (hn : 2^32 ≤ N) (hz : z ∈ shapeCodes N) (dirs : Array VecZ) :
    Enclosed (pageCost N) (Codec.page.pack
      ⟨dirs,writeKeys N globalCap fun k ↦ Catalogue.rows (2^z.1) (2^z.2)
        (Catalogue.block Build.D Build.Q (Words.boxBits N) N
          (Catalogue.weights Build.D Build.Q) z k)⟩) := by
  obtain ⟨ha,hb⟩ := shapeBounds hn hz
  apply keys (d := Codec.rows) #[]
  intro k hk
  exact orderRows ha hb (fun _ hc ↦ block hn hz hk hc)

theorem pageEmpty (N : ℕ) : Enclosed (pageCost N) (Codec.page.pack ⟨#[],#[]⟩) := by
  have he : 1 ≤ pageCost N := Nat.succ_pos _
  exact Enclosed.single (z := 0) (Nat.zero_le _) he

theorem dimWidth : LogWidth dimCount := by
  refine ((LogWidth.fixed 9).add ((LogWidth.fixed 2).mul
    (LogWidth.bitCount.add (LogWidth.fixed 9)))).ofBound ?_
  intro N _
  unfold dimCount
  omega

theorem catalogue : Family Codec.boxes (fun N ↦ Direction.store N Direction.table) := by
  refine ⟨_,cost dimWidth (cost dimWidth pageWidth),fun N hn ↦ ?_⟩
  unfold Direction.store Catalogue.bank Catalogue.bankFrom Codec.boxes Codec.plane
  apply tabulate
  intro i
  apply tabulate
  intro j
  dsimp only
  split
  · rename_i hsize
    have hz : (i.val,j.val) ∈ shapeCodes N := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr i.isLt,Finset.mem_range.mpr j.isLt⟩,?_⟩
      rw [gridCard]
      exact hsize
    exact page hn hz _
  · exact pageEmpty N

theorem boxes (w p : Bool) :
    Family Codec.boxes (fun N ↦ (queryTree w p N).boxes) := by
  simp only [queryTree,LeafPath.computedTree,Level.make]
  exact catalogue

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
