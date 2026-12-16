import FastPanelSeries

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def band (N : ℕ) := spanP N * grid N / N.sqrt

def residue (N s j : ℕ) := (s*j+band N) % grid N

theorem halfWidth (hn : 2^32 ≤ N) : widthNum N = 32*spanP N := by
  have hh := sparseFrom (N:=N) (by omega : 2^24 ≤ N)
  rw [widthNum,ite_eq_left hh,min_eq_right (by omega)]

theorem boundMod {a b m : ℕ} (hm : 0 < m) (q : ℤ)
    (h : |(a : ℤ)-q*m| ≤ (b:ℤ)) : (a+b)%m ≤ 2*b := by
  have h' := abs_le.mp h
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have e : (a:ℤ)+b = (a+b-q*m) + q*m := by ring
  have ht : ((a:ℤ)+b)%m ≤ 2*b := by
    rw [e,Int.add_mul_emod_self_right]
    by_cases hlt : (a:ℤ)+b-q*m < m
    · rw [Int.emod_eq_of_lt (by omega) hlt]
      omega
    · exact (Int.emod_lt_of_pos _ hm').le.trans (by omega)
  exact_mod_cast ht

theorem selected (hn : 2^32 ≤ N) (ha : active N s j) : residue N s j ≤ 2*band N := by
  have h := (chosenEq (by omega : 2 ≤ N) s j).mpr ha
  simp only [chosen,decide_eq_true_eq] at h
  rw [halfWidth hn,Nat.cast_mul,Nat.cast_ofNat] at h
  have hk : (0 : ℤ) < N.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
  apply boundMod (gridAll N).1 (nearest ((s:ℤ)*j) (grid N))
  rw [Nat.cast_mul,band,Int.natCast_ediv,Nat.cast_mul,Int.le_ediv_iff_mul_le hk]
  linarith only [h]

end Rectangles.Analysis.Digits.Fast.Panel
