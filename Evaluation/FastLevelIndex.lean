import FastIndexCore
import FastReaderCore
import FastChartSlots
import FastRegQuery
import FastLevelNear
import FastLevelDepth
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}

theorem indexSize (N d D : ℕ) (T : Box.Store) :
    (index N d D T).size = N.sqrt/d ∧
      ∀ i < (index N d D T).size, ((index N d D T).getD i #[]).size = slots N d := by
  simp only [index,Array.size_ofFn]
  exact ⟨trivial,fun _ hi => by rw [tabGet _ _ hi,Array.size_ofFn]⟩

theorem atCellEq {e : ℕ} (T : Box.Store) (hs : s < grid N) (hd : 0 < d)
    (he : 0 < e) (hr : e ≤ N.sqrt) (ha : d ∣ e) (D : ℕ) :
    atCell N s d e (index N d D T) =
      prepare N T s (localScale N d) (e/D*D) e := by
  have hp := Nat.div_pos (Nat.le_of_dvd he ha) hd
  have hi : e/d-1 < N.sqrt/d := by have : e/d ≤ N.sqrt/d := Nat.div_le_div_right hr; omega
  have hm : 0 < localSize N d := hd.trans_le (le_max_right _ _)
  have ht : 0 < N.sqrt := he.trans_le hr
  have hb : 0 < Line.bins N (localSize N d) := by unfold Line.bins; positivity
  have hj : Transfer.cell N s (localSize N d) < slots N d := by
    rw [Transfer.cellEq]
    exact binRange hs hb
  unfold atCell index
  rw [tabGet _ _ hi]
  dsimp only
  rw [tabGet _ _ hj]
  dsimp only
  rw [Nat.sub_add_cancel hp,Nat.div_mul_cancel ha]
  apply samePlan
  simp only [Transfer.cellEq]
  exact representativeEq hb s

def space (H : Index) := ∑ i ∈ Finset.range H.size, (H.getD i #[]).size

theorem indexSpace (N d D : ℕ) (T : Box.Store) : space (index N d D T) = localSlots N d := by
  obtain ⟨hs,h⟩ := indexSize N d D T
  unfold space
  rw [Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi)),
    Finset.sum_const,Finset.card_range,hs,smul_eq_mul]
  rfl

theorem allSpace (hn : 2^32 ≤ N) (T : Box.Store) :
    let a := precompute N T
    space a.high + space a.mid + space a.low ≤ 393216*N := by
  simp only [precompute,indexSpace]
  exact localTotal hn

end Rectangles.Analysis.Digits.Fast.Level
