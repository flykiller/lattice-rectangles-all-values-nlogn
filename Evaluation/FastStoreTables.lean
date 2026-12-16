import FastStoreColumns
import FastInterpFinal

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
open Level
attribute [local irreducible] TransferWidth.slope RadialNode.prepare CyclicRow.build
  WidthProof.factor Transfer.line

theorem geometry : ∃ K : ℕ, ∀ N, 2^32 ≤ N → InterpWidth.Data N (K*precision N) := by
  obtain ⟨M,_,_,_,_,_,_,hm⟩ := InterpWidth.uniform
  refine ⟨TransferWidth.slope M,fun N hn ↦ ?_⟩
  have hh : TransferWidth.Bounds N (TransferWidth.slope M*precision N) :=
    (hm N hn).1.2.2.2.1
  apply InterpWidth.data hn hh.toSize
  apply Nat.mul_le_mul_right
  unfold TransferWidth.slope
  omega

theorem weights :
    Family Codec.scalars (fun N ↦ (queryRows N).kernel.weights) := by
  obtain ⟨K,h⟩ := geometry
  have hb := ((Linear.coeff.add (Linear.fixed 7)).add (Linear.fixed 1)).add
    ((Linear.bit.mul K).mul 7)
  let v := fun N ↦ (queryRows N).kernel.weights
  have hf : Family Codec.vec (fun N ↦ (v N).first) := by
    apply singleVec hb
    intro N hn
    simp only [v,queryRows,InterpWidth.tables,Center.init,Center.constants,Center.setupEq]
    exact InterpWidth.seeds (h N hn) (d := 1) (.inl rfl) _
  have hs : Family Codec.vec (fun N ↦ (v N).second) := by
    apply singleVec hb
    intro N hn
    simp only [v,queryRows,InterpWidth.tables,Center.init,Center.constants,Center.setupEq]
    exact InterpWidth.seeds (h N hn) (d := 2) (.inr rfl) _
  exact hf.pair hs

theorem rows : Record (Codec.rowTables.via queryRows) := by
  apply record
  unfold Codec.rowTables
  apply Family.via
  have hw := weights
  simp only [queryRows,InterpWidth.tables] at hw ⊢
  exact ((series (d' := 1) (.inl rfl)).pair (series (d' := 2) (.inr rfl))).pair
    ((powers orders).pair hw)

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
