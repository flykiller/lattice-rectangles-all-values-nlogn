import FastStoreTags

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

theorem tagsStage (hc : TagChild B G) (hm : localSize N t ≤ B) :
    TagBank B (Level.stage A b k N t D w p q G) := by
  intro i j
  let f := Transfer.roll A b k N t D (localSize N t) w p q G
  let g := Transfer.rolled A b k N t D (localSize N t) w p q G
  rw [Level.stage,fillEq]
  by_cases hi : i ≤ N.sqrt/t
  · rw [scanEq (#[] : RowZ) f g rfl (fun _ ↦ rfl) hi]
    exact tagsRoll hc hm A b k N t D w p q i j
  · have he : (Line.scan #[] f (N.sqrt/t)).getD i #[] = #[] := by
      have ho : ¬ i < (Line.scan #[] f (N.sqrt/t)).size := by rw [scanSize]; omega
      rw [Array.getD_eq_getD_getElem?,getElem?_neg (Line.scan #[] f (N.sqrt/t)) i ho]
      rfl
    rw [he]
    simpa [Array.getD] using (tagsNil (B := B))

def tagLimit (N : ℕ) := localSize N (Level.width N 2) + localSize N (Level.width N 3) +
  localSize N (Level.width N 4)

theorem tagWidth : LogWidth tagLimit :=
  ((locals (levelWidth 2 (by decide))).add (locals (levelWidth 3 (by decide)))).add
    (locals (levelWidth 4 (by decide)))

theorem tagsBuild (A : ℕ → Weights) (b k N : ℕ) (w p : Bool) (R : ReadZ) :
    let V := Level.build A b k N w p R
    TagBank (tagLimit N) V.high ∧ TagBank (tagLimit N) V.mid ∧ TagBank (tagLimit N) V.low := by
  intro V
  have hl : TagBank (tagLimit N) V.low :=
    tagsStage (G := none) trivial (t := Level.width N 2) (by unfold tagLimit; omega)
  have hm : TagBank (tagLimit N) V.mid :=
    tagsStage (tagsChild hl N _ _) (t := Level.width N 3) (by unfold tagLimit; omega)
  have hh : TagBank (tagLimit N) V.high :=
    tagsStage (tagsChild hm N _ _) (t := Level.width N 4) (by unfold tagLimit; omega)
  exact ⟨hh,hm,hl⟩

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
