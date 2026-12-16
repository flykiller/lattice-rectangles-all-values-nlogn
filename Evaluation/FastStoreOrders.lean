import FastStoreKeys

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

noncomputable def rowsCost (N : ℕ) :=
  Enclosed.cost (2^precision N) (axisCost (2^precision N) (blockCost N+blockCost N+1))

theorem rowsWidth : LogWidth rowsCost :=
  cost Linear.bit.power (axisWidth Linear.bit.power
    ((blockWidth.add blockWidth).add (LogWidth.fixed 1)))

theorem orderRows {f : OrderCode → Box.Block} (ha : a+1 ≤ 2^precision N)
    (hb : b+1 ≤ 2^precision N)
    (h : ∀ c ∈ orderCodes a b, Enclosed (blockCost N) (Codec.block.pack (f c))) :
    Enclosed (rowsCost N) (Codec.rows.pack (Catalogue.rows a b f)) := by
  have ht : Enclosed (Enclosed.cost (b+1) (axisCost (a+1) (blockCost N+blockCost N+1)))
      (Codec.rows.pack (Catalogue.rows a b f)) := by
    unfold Catalogue.rows Codec.rows Codec.plane
    apply tabulate
    intro i
    apply axisIn
    intro j hj
    rw [axisZ,Finset.mem_Icc] at hj
    have hu (w : Bool) : Enclosed (blockCost N) (Codec.block.pack (f (((i.val:ℤ)+1,j),w))) := by
      apply h
      simp only [orderCodes,directions,Finset.mem_product,Finset.mem_Icc,Finset.mem_univ,and_true]
      omega
    exact (hu false).joined (hu true)
  exact ht.up (Enclosed.costMono hb (Enclosed.costMono (by omega) le_rfl))

theorem shapeBounds (hn : 2^32 ≤ N) (hz : z ∈ shapeCodes N) :
    2^z.1+1 ≤ 2^precision N ∧ 2^z.2+1 ≤ 2^precision N := by
  have h := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    (sizeDepth hn (Finset.mem_filter.mp hz).2).2.2
  rw [gridCard] at h
  exact ⟨(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h,
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans h⟩

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
