import FastLevelSize
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}

theorem stageBound {C : ChildZ} {h : ℕ} (hc : ChildBound h C)
    (A : ℕ → Weights) (b k N d D : ℕ) (w p : Bool) (R : ReadZ) :
    Bounded (h+1) (stage A b k N d D w p R C) := by
  intro i j
  let f := Transfer.roll A b k N d D (localSize N d) w p R C
  rw [stage,fillEq]
  by_cases hi : i ≤ N.sqrt/d
  · rw [scanEq (#[] : RowZ) f (Transfer.rolled A b k N d D (localSize N d) w p R C)
      rfl (fun _ => rfl) hi]
    cases i with
    | zero => exact emptySized _
    | succ i => exact rollSize hc _ _ _ _ _ _ _ _ _ _ i j _
  · have he : (Line.scan #[] f (N.sqrt/d)).getD i #[] = #[] := by
      have ho : ¬ i < (Line.scan #[] f (N.sqrt/d)).size := by rw [scanSize]; omega
      rw [Array.getD_eq_getD_getElem?,getElem?_neg (Line.scan #[] f (N.sqrt/d)) i ho]
      rfl
    rw [he]
    exact emptySized _

theorem chooseBound {h : ℕ} {T : BankZ} (hh : Bounded h T) (N u d : ℕ) :
    ChildBound h (choose N u d T) := by
  unfold choose
  split
  · exact hh
  · trivial

theorem depth (A : ℕ → Weights) (b k N : ℕ) (w p : Bool) (R : ReadZ) :
    let t := build A b k N w p R
    Bounded 1 t.low ∧ Bounded 2 t.mid ∧ Bounded 3 t.high := by
  intro t
  have hl : Bounded 1 t.low := stageBound (C:=none) (h:=0) trivial A b k N
    (width N 2) (width N 3) w p R
  have hm : Bounded 2 t.mid := stageBound (chooseBound hl N (width N 2) (width N 3))
    A b k N (width N 3) (width N 4) w p R
  exact ⟨hl,hm,stageBound (chooseBound hm N (width N 3) (width N 4))
    A b k N (width N 4) 0 w p R⟩

end Rectangles.Analysis.Digits.Fast.Level
