import MatrixColumns

namespace Rectangles.Analysis.Digits.Fast.Catalogue.Mass
open Line Finset Polynomial
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

attribute [local irreducible] lower num div matrixBits massQ columns

theorem floorBounds (u v : ℕ) (hv : 0 < v) :
    ((u/v:ℕ):ℚ) ≤ (u:ℚ)/v ∧ (u:ℚ)/v ≤ ((u/v:ℕ):ℚ)+1 := by
  have hp : (0:ℚ) < v := by exact_mod_cast hv
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · exact_mod_cast Nat.div_mul_le_self u v
  · have hh := Nat.lt_mul_div_succ u hv
    rw [Nat.mul_comm] at hh
    exact_mod_cast hh.le

theorem twoSums (u v : J → ℕ) (hv : ∀ j, 0 < v j) :
    let a := (2:ℚ) * ∑ j : J, ((u j / v j:ℕ):ℚ)
    let b := (2:ℚ) * ∑ j : J, ((u j:ℚ) / v j)
    a ≤ b ∧ b ≤ a + 94 := by
  dsimp only
  constructor
  · exact mul_le_mul_of_nonneg_left
      (sum_le_sum (fun j _ => (floorBounds _ _ (hv j)).1)) (by norm_num)
  · have hh := Finset.sum_le_sum (s:=univ) (fun j _ =>
      (floorBounds (u j) _ (hv j)).2)
    rw [sum_add_distrib] at hh
    have hc : (∑ _j : J, (1:ℚ)) = 47 := by simp [J]
    rw [hc] at hh
    have ha := mul_le_mul_of_nonneg_left hh (show (0:ℚ) ≤ 2 by norm_num)
    rwa [mul_add, show (2:ℚ)*47 = 94 by norm_num] at ha

theorem bitsOfBounds {a : ℕ} {b : ℚ} (h : (a:ℚ) ≤ b ∧ b ≤ (a:ℚ) + 94)
    (hc : 2^118 ≤ a ∧ a + 94 < 2^119) :
    Nat.clog 2 (⌈b⌉₊+1) = 119 := by
  have hl : a ≤ ⌈b⌉₊ := Nat.cast_le.mp (h.1.trans (Nat.le_ceil _))
  have hu : ⌈b⌉₊ ≤ a+94 := by
    rw [Nat.ceil_le, Nat.cast_add,Nat.cast_ofNat]
    exact h.2
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    exact Nat.succ_le_of_lt (hu.trans_lt hc.2)
  · suffices 118 < Nat.clog 2 (⌈b⌉₊+1) from this
    rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    exact Nat.lt_succ_of_le (hc.1.trans hl)
end Rectangles.Analysis.Digits.Fast.Catalogue.Mass
