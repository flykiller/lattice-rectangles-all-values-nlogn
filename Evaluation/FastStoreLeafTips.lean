import FastStoreLayers
import FastLeafOrdered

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

def TipFits (B : ℕ) (u : Tips) : Prop :=
  let v := (Codec.tags u).2.2
  v.1 ≤ B ∧ v.2.1 ≤ B ∧ v.2.2 ≤ B

theorem extendFit {u : Tips} (h : TipFits B u) (hi : i ≤ B) :
    TipFits B (extendTips u i) := by
  cases u <;> simp only [TipFits,Codec.tags,extendTips] at h ⊢ <;> omega

theorem tipFit (hi : i ≤ B) : TipFits B (tipsAt N P i) := by
  induction i with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | succ i ih =>
    rw [tipsAt,tipsStepAt]
    have h := ih (by omega)
    split
    · exact extendFit h hi
    · exact h

def tipCount (N : ℕ) := Enclosed.cost (leafM N + 1) (100*(1+leafM N))

theorem leafTips (N : ℕ) (w : Bool) (P : LeafKey) :
    Enclosed (tipCount N) ((Codec.tips.array .empty).pack (LeafBank.stored N w P).tips) := by
  rw [LeafPath.savedTips,tipsTable]
  apply Enclosed.arrayD (d := Codec.tips) (a := Line.scan .empty (tipsStepAt N P) (leafM N)) .empty
  · intro j hj
    rw [scanSize] at hj
    have hl := Nat.le_of_lt_succ hj
    rw [scanEq Tips.empty (tipsStepAt N P) (tipsAt N P) rfl (fun _ ↦ rfl) hl]
    exact (tipWords _ (tipFit (N := N) (P := P) hl)).up (by unfold tipsCost; omega)
  · rw [scanSize]

theorem leafSize : LogWidth leafM := levelWidth 2 (by decide)

theorem tipWidth : LogWidth tipCount :=
  cost (leafSize.add (LogWidth.fixed 1))
    ((LogWidth.fixed 100).mul ((LogWidth.fixed 1).add leafSize))

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
