import FastStorePile
import FastIndexOffset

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

def MaxPlane (n m : ℕ) (a : Array (Array α)) :=
  a.size ≤ n ∧ ∀ i < a.size, (a.getD i #[]).size ≤ m

theorem planeBound {n m : ℕ} {a : Array (Array α)} (z : α) (h : MaxPlane n m a)
    (ht : ∀ i, i < a.size → ∀ j, j < (a.getD i #[]).size →
      Enclosed B (d.pack ((a.getD i #[]).getD j z))) :
    Enclosed (Enclosed.cost n (Enclosed.cost m B)) ((d.plane z).pack a) := by
  apply Enclosed.arrayD (d := d.array z) (a := a) #[] _ h.1
  intro i hi
  exact Enclosed.arrayD (d := d) z (ht i hi) (h.2 i hi)

def ShapeOK (N : ℕ) (v : BankZ) :=
  MaxPlane (N.sqrt+1) (16*N.sqrt*tagLimit N) v

theorem stageShape (h : localSize N t ≤ tagLimit N) :
    ShapeOK N (Level.stage A b k N t D w p q G) := by
  obtain ⟨hl,he,hf⟩ := stageSizes A b k N t D w p q G
  refine ⟨hl.le.trans (Nat.succ_le_succ (Nat.div_le_self _ _)),?_⟩
  intro i hi
  rw [hl] at hi
  cases i with
  | zero => rw [he]; exact Nat.zero_le _
  | succ i =>
    rw [hf i (by omega)]
    exact Nat.mul_le_mul_left _ h

theorem shapes (A : ℕ → Weights) (b k N : ℕ) (w p : Bool) (R : ReadZ) :
    let V := Level.build A b k N w p R
    ShapeOK N V.high ∧ ShapeOK N V.mid ∧ ShapeOK N V.low := by
  intro V
  exact ⟨stageShape (t := Level.width N 4) (by unfold tagLimit; omega),
    stageShape (t := Level.width N 3) (by unfold tagLimit; omega),
    stageShape (t := Level.width N 2) (by unfold tagLimit; omega)⟩

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
