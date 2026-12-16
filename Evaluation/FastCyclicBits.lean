import FastCyclicSign
namespace Rectangles.Analysis.Digits.Fast.CyclicRow
open Line Line.Fixed Safe Far Finset 
open Nodal (orders)
open scoped ComplexConjugate IntermediateField
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
variable {N n i j k d b m a : ℕ}

variable {u : Code} {x : ℝ}

def first (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => if p k then first p k else k+1

theorem firstEq {p : ℕ → Bool} (he : ∀ i, p i = true ↔ b ≤ i) (h : b ≤ k) :
    first p k = b := by
  induction k with
  | zero => rw [first]; omega
  | succ k ih =>
    rw [first]
    split
    · rename_i g
      exact ih ((he _).mp g)
    · rename_i g
      have := mt (he _).mpr g
      omega

def bits (n D : ℕ) (u : Code) :=
  first (fun i => leCode n u (num ((2^i*D)^2))) (Nat.clog 2 (u.bound+1))

theorem bitsEq (hn : 0 < n) (hd : 0 < d) (hx : 0 ≤ x)
    (hu : Exact n u ((x*(d:ℝ))^2)) :
    bits n d u = Nat.clog 2 ⌈x⌉₊ := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he (i : ℕ) : leCode n u (num ((2^i*d)^2)) = true ↔ Nat.clog 2 ⌈x⌉₊ ≤ i := by
    rw [leEq hn hu (natural n _),Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.ceil_le]
    push_cast
    rw [sq_le_sq₀ (by positivity) (by positivity),mul_le_mul_iff_of_pos_right hd']
  apply firstEq he
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.ceil_le]
  have hb := Cert.good hu |>.bounded
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hb
  have hu' : x ≤ (u.bound:ℝ)+1 := by
    have hg : x ≤ x*d := le_mul_of_one_le_right hx (by exact_mod_cast hd)
    nlinarith [sq_nonneg (x*d-1)]
  exact hu'.trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (u.bound+1))

