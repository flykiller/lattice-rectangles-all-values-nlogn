import FastCyclicCert
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.RationalRoot
namespace Rectangles.Analysis.Digits.Fast.CyclicRow
open Line Line.Fixed Safe Far Finset 
open Nodal (orders)
open scoped ComplexConjugate IntermediateField
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
variable {N n i j k d b m a : ℕ}

variable {u : Code} {z : ℂ}

theorem intLower {x : ℚ} (hi : IsIntegral ℤ x) (hx : x ≠ 0) :
    1 ≤ ‖algebraMap ℚ ℂ x‖ := by
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  rw [← hk]
  have hn : k ≠ 0 := by intro h; rw [h,map_zero] at hk; exact hx hk.symm
  have ha : (1:ℤ) ≤ |k| := by have := abs_pos.mpr hn; omega
  simp only [eq_intCast,map_intCast,Complex.norm_intCast]
  exact_mod_cast ha

def depth (n : ℕ) (u : Code) := Nat.clog 2 (u.bound+1) * (4*n)

theorem separated (hn : 0 < n) (h : Cert n u z) (hz : z ≠ 0) :
    1 ≤ ‖z‖ * (2:ℝ)^depth n u := by
  classical
  let : FiniteDimensional ℚ (K n) := IntermediateField.adjoin.finiteDimensional (rootInt hn)
  obtain ⟨t,ht,hi,hb⟩ := h.lift
  have hne : t ≠ 0 := by intro h0; apply hz; rw [← ht,h0]; rfl
  have hh := intLower (Algebra.isIntegral_norm ℚ hi)
    ((Algebra.norm_ne_zero_iff (R:=ℚ)).mpr hne)
  let ι := (K n).val
  let S := (univ : Finset (K n →ₐ[ℚ] ℂ)).erase ι
  have hc : S.card ≤ 4*n := by
    refine le_trans (card_le_univ _) ?_
    rw [AlgHom.card]
    exact degreeBound hn
  let p := Nat.clog 2 (u.bound+1)
  have he (σ : K n →ₐ[ℚ] ℂ) : ‖σ t‖ ≤ (2:ℝ)^p := by
    exact (hb σ).trans (by exact_mod_cast
      (show u.bound ≤ 2^p from (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)))
  rw [Algebra.norm_eq_prod_embeddings,← mul_prod_erase _ (fun σ : K n →ₐ[ℚ] ℂ => σ t) (mem_univ ι),
    norm_mul,norm_prod] at hh
  change 1 ≤ ‖(t:ℂ)‖ * ∏ σ ∈ S, ‖σ t‖ at hh
  rw [ht] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc
    _ ≤ ∏ _σ ∈ S, (2:ℝ)^p :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => he σ)
    _ = (2:ℝ)^(p*S.card) := by rw [prod_const,pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left p hc)

