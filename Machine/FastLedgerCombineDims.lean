import FastLedgerCombineShape

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

namespace Combine
open Factors
variable {b : α → ℕ} {a' : α → ℕ} {ps : List ℕ}

def split2 (k : ℕ) := least k = 2 ∧ 8 ≤ primary k
instance splitDec (k : ℕ) : Decidable (split2 k) := by unfold split2; infer_instance

def offset (k : ℕ) := if split2 k then 1 else 0
def dims (k : ℕ) := axes k (CRT.bases k)

theorem tail (hk : 1 < k) :
    axes k (CRT.bases (rest k)) = (CRT.bases (rest k)).map (radixAt k) := by
  have hn : least k ∉ CRT.bases (rest k) := by
    have hu : (CRT.bases k).Nodup := List.nodup_dedup _
    rw [Factors.bases hk] at hu
    exact (List.nodup_cons.mp hu).1
  have hv : 2 ∉ CRT.bases (rest k) := by
    intro he
    have h := (sorted k)
    rw [Factors.bases hk] at h
    have ht := (List.pairwise_cons.mp h).1 _ he
    have hu := (leastPrime k).two_le
    exact hn ((le_antisymm ht hu).symm ▸ he)
  unfold axes
  rw [List.map_eq_flatMap]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro p hp
  have he : p ≠ 2 := by rintro rfl; exact hv hp
  rw [shapeAt,ite_eq_right (not_and_of_not_left _ he)]
  rfl

theorem single (hn : ¬ split2 k) : dims k = (CRT.bases k).map (radixAt k) := by
  by_cases hk : 1 < k
  · rw [dims,Factors.bases hk]
    change shapeAt (least k) (primary k) ++ axes k (CRT.bases (rest k)) = _
    unfold split2 at hn
    rw [tail hk,shapeAt,ite_eq_right hn]
    rfl
  have : k ≤ 1 := by omega
  interval_cases k <;> simp [dims,axes,CRT.bases]

theorem doubled (h : split2 k) : 1 < k := by
  have hl := primaryBound k
  have hh := h.2
  omega

theorem two (h : split2 k) :
    dims k = 2 :: primary k / 4 :: (CRT.bases (rest k)).map (radixAt k) := by
  have hk := doubled h
  rw [dims,Factors.bases hk]
  change shapeAt (least k) (primary k) ++ axes k (CRT.bases (rest k)) = _
  unfold split2 at h
  rw [tail hk,shapeAt,ite_eq_left h]
  rfl

theorem length (k : ℕ) : (dims k).length = arity k + offset k := by
  by_cases h : split2 k
  · rw [two h,arity,Factors.bases (doubled h),offset,ite_eq_left h]
    simp
  rw [single h,List.length_map,offset,ite_eq_right h]; rfl

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
