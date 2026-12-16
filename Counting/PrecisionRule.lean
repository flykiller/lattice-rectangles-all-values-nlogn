import Parameters

namespace Rectangles.Analysis.Safe
open Real

-- Upper approximation of 2 pi / (9 log 2), with the grid ratio retained.
def exponentBits (N : ℕ) :=
  (126 * (2*precision N+69)*N + 125*grid N - 1) / (125*grid N)

def places (N : ℕ) := 4 + exponentBits N

noncomputable def depth (N : ℕ) := 2*π*(2*((precision N:ℝ)+32)+5)/(9*grid N)

theorem gridAll (N : ℕ) : 0 < grid N ∧ 3*N < 2*grid N := by
  have he : (3*N+1)/2+1 ≤ grid N := Nat.le_pow_clog (by decide : 1 < 2) _
  omega

theorem exponentSandwich (N : ℕ) :
    126*(2*precision N+69)*N ≤ exponentBits N*(125*grid N) ∧
    exponentBits N*(125*grid N) < 126*(2*precision N+69)*N + 125*grid N := by
  have := gridAll N
  let a := 126*(2*precision N+69)*N
  let b := 125*grid N
  have hb : 0 < b := by unfold b; omega
  change a ≤ ((a+b-1)/b)*b ∧ ((a+b-1)/b)*b < a+b
  have h := Nat.mod_add_div' (a+b-1) b
  have hr := Nat.mod_lt (a+b-1) hb
  omega

theorem exponentCeiling (N : ℕ) :
    depth N * N ≤ exponentBits N * log 2 := by
  have h : (0:ℝ) < grid N := by exact_mod_cast (gridAll N).1
  have hl : 0 < log 2 := by linarith [log_two_gt_d9]
  have hc : 2*π*125 ≤ 126*9*log 2 := by linarith [pi_lt_d4,log_two_gt_d9]
  have hh : 126*(2*(precision N:ℝ)+69)*N ≤ exponentBits N*(125*(grid N:ℝ)) :=
    by exact_mod_cast (exponentSandwich N).1
  unfold depth
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ (2*(precision N:ℝ)+69)*N by positivity),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ 9*log 2 by positivity)]

theorem exponentLinear (N : ℕ) : exponentBits N ≤ 2*precision N+69 := by
  have h := (exponentSandwich N).2
  have hg := (gridAll N).2
  have hc : 126*N ≤ 125*grid N := by omega
  by_contra! h'
  have := Nat.mul_le_mul_right (125*grid N) (show 2*precision N+69+1 ≤ exponentBits N by omega)
  nlinarith only [this,h,Nat.mul_le_mul_left (2*precision N+69) hc]

end Rectangles.Analysis.Safe
