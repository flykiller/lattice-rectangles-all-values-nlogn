import FastLevelIndex
import FastLevelBuild
import LocalCost
import FastRamNearest

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s d D e : ℕ} 

open Line Line.Fixed Level Transfer

/-- Row zero of the coefficient bank is empty. The plan for coefficient row
    i+1 is stored at row i of the plan array. -/
theorem stageSizes (A : ℕ → Weights) (b k N d D : ℕ) (u p : Bool) (R : ReadZ)
    (C : ChildZ) :
    let T := Level.stage A b k N d D u p R C
    T.size = N.sqrt/d+1 ∧ (T.getD 0 #[]).size = 0 ∧
      ∀ i < N.sqrt/d, (T.getD (i+1) #[]).size = Level.slots N d := by
  let f := Transfer.roll A b k N d D (localSize N d) u p R C
  let rows := Transfer.rolled A b k N d D (localSize N d) u p R C
  change (Level.fill f (N.sqrt/d)).size = N.sqrt/d+1 ∧
    ((Level.fill f (N.sqrt/d)).getD 0 #[]).size = 0 ∧
    ∀ i < N.sqrt/d, ((Level.fill f (N.sqrt/d)).getD (i+1) #[]).size = Level.slots N d
  rw [fillEq,Line.scanSize]
  refine ⟨rfl,?_,?_⟩
  · rw [Line.scanEq (#[] : RowZ) f rows rfl (fun _ ↦ rfl) (Nat.zero_le _)]
    rfl
  · intro i hi
    rw [Line.scanEq (#[] : RowZ) f rows rfl (fun _ ↦ rfl) hi]
    simp only [rows,Transfer.rolled,Transfer.roll,Array.size_ofFn,Level.slots]

def blockRow (d e : ℕ) := (e-1)/d
def blockColumn (N s d : ℕ) := Transfer.cell N s (localSize N d)
def blockOffset (N s d e : ℕ) :=
  (blockRow d e - 1)*Level.slots N d + blockColumn N s d
def enabled (d D e : ℕ) := floorBlock d e / D * D ≠ floorBlock d e

theorem floorRow (hd : 0 < d) (e : ℕ) : floorBlock d e / d = blockRow d e :=
  Nat.mul_div_cancel _ hd

theorem enabledRow (ha : enabled d D e) (hr : e ≤ N.sqrt) :
    0 < blockRow d e ∧ blockRow d e ≤ N.sqrt/d := by
  refine ⟨?_,Nat.div_le_div_right (by omega : e-1 ≤ N.sqrt)⟩
  by_contra! h
  have he : floorBlock d e = 0 := by
    change blockRow d e * d = 0
    rw [show blockRow d e = 0 by omega,zero_mul]
  exact ha (by rw [he,Nat.zero_div,zero_mul])

theorem columnLt (hn : 2^32 ≤ N) (hs : s < grid N) (hd : 0 < d) :
    blockColumn N s d < Level.slots N d := by
  have hm : 0 < localSize N d := hd.trans_le (le_max_right _ _)
  have ht := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hb : 0 < Line.bins N (localSize N d) := by unfold Line.bins; positivity
  rw [blockColumn,Transfer.cellEq]
  exact Line.binRange hs hb

theorem offsetLt (hn : 2^32 ≤ N) (hs : s < grid N) (hd : 0 < d)
    (ha : enabled d D e) (hr : e ≤ N.sqrt) :
    blockOffset N s d e < Line.localSlots N d := by
  obtain ⟨hp,hq⟩ := enabledRow ha hr
  have hc := columnLt hn hs hd
  have hl := Nat.mul_le_mul_right (Level.slots N d)
    (show blockRow d e - 1 + 1 ≤ N.sqrt/d by omega)
  rw [Nat.succ_mul] at hl
  change _ < N.sqrt/d * Level.slots N d
  exact (Nat.add_lt_add_left hc _).trans_le hl


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
