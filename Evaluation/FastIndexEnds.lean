import FastIndexPrefix

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N x l r : ℕ} {M : Mem w}

open Line Level Assignment

def startRight : List Assignment :=
  [.binary 22 21 29 (.op .lt),copyAt 22 10]

def startLeft : List Assignment :=
  [.literal 10 1,.binary 21 10 10 (.op .sub)]

def indexBoth := startRight ++ indexPrefix 30 ++ startLeft ++ indexPrefix 39

structure IndexRequest (N x l r : ℕ) (M : Mem w) : Prop extends ParametersAt N x M where
  left : M 21 = (l:Word w)
  right : M 22 = (r:Word w)

structure SavedBoth (N x l r : ℕ) (M : Mem w) : Prop extends ParametersAt N x M where
  first : SavedPrefix N x r 30 M
  second : SavedPrefix N x (l-1) 39 M
  last : (M 22).val = r
  before : (M 10).val = l-1
  empty : (M 29).val = 0 ↔ l ≤ r

theorem rightEq (h : IndexRequest N x l r M) (hl : l < 2^w) (hr : r < 2^w) :
    let T := execute M startRight
    IndexRequest N x l r T ∧ T 10 = (r:Word w) ∧ ((T 29).val = 0 ↔ l ≤ r) ∧
      ∀ i ≥ 30, T i = M i := by
  intro T
  have hp : ParametersAt N x T := by
    refine h.toParametersAt.agree rfl rfl ?_
    intro i hi hj
    change Function.update (Function.update M 29 _) 10 _ i = _
    rw [Function.update_of_ne (by omega : i ≠ 10),Function.update_of_ne (by omega : i ≠ 29)]
  refine ⟨⟨hp,h.left,h.right⟩,(selfAnd (M 22)).trans h.right,?_,?_⟩
  · change (wrap w (if (M 22).val < (M 21).val then 1 else 0)).val = 0 ↔ _
    rw [h.left,h.right,valNat hl,valNat hr,wrapEq]
    by_cases ht : r < l
    · have hw : 1 < 2^w := by omega
      rw [ite_eq_left ht,valNat hw]
      omega
    · rw [ite_eq_right ht,valNat (by omega : 0 < 2^w)]
      omega
  · intro i hi
    exact preserved ((by decide : Assignment.slots startRight ≤ 30).trans hi)

theorem leftEq (hl : 1 ≤ l) (h : M 21 = (l:Word w)) :
    execute M startLeft 10 = ((l-1:ℕ):Word w) := by
  change alu .sub (M 21) ((1:ℕ):Word w) = _
  rw [h,subEq,← Nat.cast_sub hl]

theorem leftKeep (M : Mem w) (i : ℕ) (hi : 11 ≤ i) : execute M startLeft i = M i :=
  (Function.update_of_ne (by omega : i ≠ 10) _ _).trans
    (Function.update_of_ne (by omega : i ≠ 10) _ _)

def readBoth (N x : ℕ) (M : Mem w) (P : PreparedZ) : Option Pieces × Option Pieces :=
  if (M 29).val = 0 then
    (if (M 22).val = 0 then none else some (savedPieces N x 30 M P),
     if (M 10).val = 0 then none else some (savedPieces N x 39 M P))
  else (none,none)

theorem SavedBoth.matches (h : SavedBoth N x l r M) (P : PreparedZ) :
    readBoth N x M P = (Level.query N x P l r).data := by
  rw [readBoth,Level.query]
  by_cases hl : l ≤ r
  · rw [ite_eq_left (h.empty.mpr hl),ite_eq_left hl,h.last,h.before,
      h.first.matches,h.second.matches]
  · rw [ite_eq_right (mt h.empty.mp hl),ite_eq_right hl]

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
