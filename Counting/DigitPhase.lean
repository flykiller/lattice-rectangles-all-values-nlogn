import FastSeedCode
import DigitInverse
import KernelMass

namespace Rectangles.Analysis.Digits
open Line Line.Fixed Seeds Poles
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def geomAt (Q : ℕ) (a : Code) := mul a (inv Q (sub (num 1) a))
def momentAt (Q : ℕ) (a : Code) := mul (geomAt Q a) (inv Q (sub (num 1) a))

noncomputable section
variable {d k n Q : ℕ} {a : Code} {x : ℂ}

theorem rootReduce (hd : 0 < d) (k : ℕ) : root d ^ k = root d ^ (k%d) := by
  calc
    _ = root d ^ (k%d + d*(k/d)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,(primitiveRoot hd).pow_eq_one,one_pow,mul_one]

theorem goodPhase (hd : 0 < d) (k : ℕ) : Good (phase d k) (root d ^ k) := by
  refine ⟨?_,fun H => ?_⟩
  · simp [phase,norm_pow,(primitiveRoot hd).norm'_eq_one hd.ne']
  · let c : ℤ := 2*↑(k%d)
    have hc : |c| ≤ 6*(d:ℤ) := by
      have := Nat.mod_lt k hd
      unfold c
      rw [abs_of_nonneg (by positivity)]
      omega
    have he : root d ^ k = Complex.exp (argument true c d) := by
      rw [rootReduce hd,root,← Complex.exp_nat_mul]
      congr 1
      unfold c
      generalize k%d = r
      apply Complex.ext <;> simp [argument,Complex.div_natCast_re,Complex.div_natCast_im]
      ring
    rw [he]
    exact seedCorrect H hd hc (by simp [argument])

theorem Good.divideNat (h : Good a x) (hn : 0 < n) :
    Good (divide a n) (x/(n:ℂ)) := by
  have hh : ‖(n:ℂ)⁻¹‖ ≤ (↑(1:ℕ):ℝ) := by
    rw [norm_inv,Complex.norm_natCast,Nat.cast_one]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  rw [div_eq_mul_inv]
  exact h.product ((goodNum n).inverse (by exact_mod_cast hn.ne') hh)

theorem Good.kernel (h : Good a x) (hx : x ≠ 1) (hq : ‖(1-x)⁻¹‖ ≤ (Q:ℝ)) :
    Good (geomAt Q a) (geom x) ∧ Good (momentAt Q a) (moment x) := by
  have h1 : Good (num 1) 1 := by simpa using goodNum 1
  have hi := (h1.minus h).inverse (sub_ne_zero.mpr (Ne.symm hx)) hq
  have hg : Good (geomAt Q a) (geom x) := by
    rw [geom,div_eq_mul_inv]
    exact h.product hi
  refine ⟨hg,?_⟩
  rw [moment,show x/(1-x)^2 = geom x*(1-x)⁻¹ by rw [geom,div_eq_mul_inv,div_eq_mul_inv,← inv_pow]; ring]
  exact hg.product hi

theorem phaseBound (hd : 0 < d) (hk : root d ^ k ≠ 1) :
    ‖(1-root d ^ k)⁻¹‖ ≤ (↑(2*d:ℕ):ℝ) := by
  rw [rootReduce hd] at hk ⊢
  have hl := Nat.mod_lt k hd
  have hp : 0 < k%d := by
    by_contra! h
    exact hk (by rw [show k%d = 0 by omega,pow_zero])
  have hg := Spread.geomTwo hp hl
  have hn : ‖root d ^ (k%d)‖ = 1 := by rw [norm_pow,(primitiveRoot hd).norm'_eq_one hd.ne',one_pow]
  rw [geom,norm_div,hn,one_div] at hg
  rw [norm_inv]
  have h1 := inv_le_one_of_one_le₀ (show (1:ℝ) ≤ ↑(k%d) by exact_mod_cast hp)
  have h2 := inv_le_one_of_one_le₀ (show (1:ℝ) ≤ ↑(d-k%d:ℕ) by exact_mod_cast (show 1 ≤ d-k%d by omega))
  push_cast
  exact hg.trans (by nlinarith)

end
end Rectangles.Analysis.Digits
