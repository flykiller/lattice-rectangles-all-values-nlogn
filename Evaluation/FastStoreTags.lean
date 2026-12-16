import FastStoreIndex
import FastLevelDepth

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
open Level Transfer
attribute [local irreducible] Transfer.line RadialNode.nodes LeafPath.computedTree
variable {A : ℕ → Weights} {H D m r b t : ℕ} {w p : Bool} {V : BankZ} {G : ChildZ} {q : ReadZ}

def TagsOK (B : ℕ) (xs : Pile) := ∀ v ∈ xs, v.1 ≤ B
def TagBank (B : ℕ) (v : BankZ) := ∀ i j, TagsOK B ((v.getD i #[]).getD j [])
def TagChild (B : ℕ) : ChildZ → Prop
  | none => True
  | some (_,T) => TagBank B T

theorem tagsNil : TagsOK B [] := by simp [TagsOK]

theorem tagsMerge {xs : Pile} (h : TagsOK B xs) (ys : Pile) :
    TagsOK B (Transfer.merge xs ys) := by
  induction xs generalizing ys with
  | nil => exact tagsNil
  | cons a xs ih =>
    cases ys with
    | nil => exact tagsNil
    | cons u ys =>
      rw [Transfer.merge]
      intro v hv
      rcases List.mem_cons.mp hv with rfl|ht
      · exact h a (List.mem_cons_self ..)
      · exact ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) ys v ht

theorem tagsChild (h : TagBank B V) (N i j : ℕ) : TagChild B (Level.choose N i j V) := by
  unfold Level.choose
  split
  · exact h
  · trivial

theorem tagsExtend (hc : TagChild B G) (hm : m ≤ B) (N s r : ℕ) (v : Coeffs) :
    TagsOK B (inheritZ N s r G ++ [(m,v)]) := by
  intro u hu
  rcases List.mem_append.mp hu with hl|hr
  · cases G with
    | none => exact tagsNil u hl
    | some a => exact (show TagBank B a.2 from hc) _ _ u hl
  · rw [List.mem_singleton] at hr
    subst u
    exact hm

theorem tagsRoll (hc : TagChild B G) (hm : m ≤ B) (A : ℕ → Weights) (b k N t D : ℕ)
    (w p : Bool) (R : ReadZ) (i j : ℕ) :
    TagsOK B ((Transfer.rolled A b k N t D m w p R G i).getD j []) := by
  induction i with
  | zero => simpa [Transfer.rolled,Array.getD] using (tagsNil (B := B))
  | succ i ih =>
    rw [Transfer.rolled,Transfer.roll]
    by_cases hj : j < 16*N.sqrt*m
    · rw [tabGet _ _ hj]
      dsimp only
      split
      · exact tagsExtend hc hm _ _ _ _
      · exact tagsMerge ih _
    · rw [Direction.getFn _ _ hj]
      exact tagsNil

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
