import FastCyclicSign
namespace Rectangles.Analysis.Digits.Fast.CyclicRow
open Line Line.Fixed Safe Far Finset 
open Nodal (orders)
open scoped ComplexConjugate IntermediateField
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
variable {N n i j k d b m a : ℕ}

variable {u v : Code} {x y : ℝ}

-- Closed integer interval, with the upper midpoint on a two-element interval.
def locate (p : ℤ → Bool) : ℕ → ℤ → ℤ → ℤ
  | 0,l,_ => l
  | t+1,l,r =>
    if l < r then
      let g := (l+r+1)/2
      if p g then locate p t g r else locate p t l (g-1)
    else l

theorem locateEq {p : ℤ → Bool} {l r z : ℤ} (he : ∀ i, p i = true ↔ i ≤ z)
    (hl : l ≤ z) (hr : z ≤ r) (hw : r-l < (2:ℤ)^k) : locate p k l r = z := by
  induction k generalizing l r with
  | zero => rw [locate]; norm_num at hw; omega
  | succ k ih =>
    rw [locate]
    rw [pow_succ] at hw
    split
    · dsimp only
      split
      · rename_i h
        exact ih ((he _).mp h) hr (by omega)
      · rename_i h
        have := mt (he _).mpr h
        exact ih hl (by omega) (by omega)
    · omega

def nearest (n : ℕ) (u v : Code) (M : ℕ) : ℤ :=
  locate (fun i => leCode n (mul (intCode (2*i-1)) v) (mul (num 2) u))
    (Nat.clog 2 (2*(M+1)+1)) (-(M:ℤ)-1) (M+1)

theorem nearestEq (hn : 0 < n) (hu : Exact n u x) (hv : Exact n v y)
    (hy : 0 < y) (M : ℕ) (h : |x/y| ≤ M) :
    nearest n u v M = round (x/y) := by
  have he (i : ℤ) :
      leCode n (mul (intCode (2*i-1)) v) (mul (num 2) u) = true ↔ i ≤ round (x/y) := by
    rw [leEq hn ((integral n _).times hv) ((natural n _).times hu),round_eq,Int.le_floor]
    push_cast
    rw [← sub_le_iff_le_add,le_div_iff₀ hy]
    constructor <;> intro t <;> linarith
  have ha := abs_le.mp h
  have hb := abs_le.mp (abs_sub_round (x/y))
  apply locateEq he
  · have hh : -(M:ℝ)-1 ≤ round (x/y) := by linarith
    exact_mod_cast hh
  · have hh : (round (x/y):ℝ) ≤ (M:ℝ)+1 := by linarith
    exact_mod_cast hh
  · have hh := Nat.le_pow_clog (by decide : 1 < 2) (2*(M+1)+1)
    have ht : 2*((M:ℤ)+1)+1 ≤ (2:ℤ)^Nat.clog 2 (2*(M+1)+1) := by exact_mod_cast hh
    omega

