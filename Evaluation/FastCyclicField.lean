import FastSampleCore
import RoundRow
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
namespace Rectangles.Analysis.Digits.Fast.CyclicRow
open Line Line.Fixed Safe Far Finset 
open Nodal (orders)
open scoped ComplexConjugate IntermediateField
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
variable {N n i j k d b m a : ℕ}

open Polynomial
theorem primitiveRoot (hn : 0 < n) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp _ hn.ne'
noncomputable abbrev K (n : ℕ) := ℚ⟮root (4*n)⟯

theorem unitInt {F L : Type} [Field L] [CommRing F] [Algebra F L] {z : L}
    (hn : 0 < n) (hz : z^n = 1) : IsIntegral F z := by
  refine ⟨Polynomial.X^n - C 1, monic_X_pow_sub_C _ hn.ne', ?_⟩
  simp [hz]

theorem rootInt (hn : 0 < n) : IsIntegral ℚ (root (4*n)) :=
  unitInt (by omega : 0 < 4*n) (primitiveRoot (by omega : 0 < 4*n)).pow_eq_one

theorem scaleRoot (hn : 0 < n) (hm : 0 < m) : root (m*n)^m = root n := by
  unfold root
  rw [← Complex.exp_nat_mul,Nat.cast_mul]
  have hx : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hy : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  congr 1
  field_simp

theorem degreeBound (hn : 0 < n) : Module.finrank ℚ (K n) ≤ 4*n := by
  have hp := monic_X_pow_sub_C (1:ℚ) (by omega : 4*n ≠ 0)
  rw [IntermediateField.adjoin.finrank (rootInt hn)]
  have he : aeval (root (4*n)) (Polynomial.X^(4*n) - C (1:ℚ)) = 0 := by
    simp [(primitiveRoot (show 0 < 4*n by omega)).pow_eq_one]
  simpa only [natDegree_X_pow_sub_C] using
    (natDegree_le_of_dvd (minpoly.dvd ℚ _ he) hp.ne_zero)

theorem memRoot (hn : 0 < n) : root n ∈ K n := by
  have h := pow_mem (show root (4*n) ∈ K n from IntermediateField.mem_adjoin_simple_self ℚ _) 4
  rwa [scaleRoot hn (by decide : 0 < 4)] at h

theorem memI (hn : 0 < n) : Complex.I ∈ K n := by
  have h := pow_mem (show root (4*n) ∈ K n from IntermediateField.mem_adjoin_simple_self ℚ _) n
  have he : root (4*n)^n = root 4 := by rw [Nat.mul_comm,scaleRoot (by decide) hn]
  have hi : root 4 = Complex.I := by
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    unfold root
    congr 1
    norm_num
    ring
  rwa [he,hi] at h

