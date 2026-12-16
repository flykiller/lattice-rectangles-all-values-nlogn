import FastCyclicField
namespace Rectangles.Analysis.Digits.Fast.CyclicRow
open Line Line.Fixed Safe Far Finset 
open Nodal (orders)
open scoped ComplexConjugate IntermediateField
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
variable {N n i j k d b m a : ℕ}

variable {u v : Code} {z w : ℂ}

structure Cert (n : ℕ) (u : Code) (z : ℂ) : Prop where
  good : Good u z
  lift : ∃ t : K n, (t:ℂ) = z ∧ IsIntegral ℤ t ∧ ∀ σ : K n →ₐ[ℚ] ℂ, ‖σ t‖ ≤ (u.bound:ℝ)

theorem certNum (n a : ℕ) : Cert n (num a) (a:ℂ) := by
  refine ⟨goodNum a,(a:K n),by simp,?_,?_⟩
  · simpa using isIntegral_algebraMap (A:=K n) (x:=(a:ℤ))
  · intro σ
    simp [num]

theorem certUnit (h : Good u z) (hu : u.bound = 1) (hm : z ∈ K n)
    (hk : 0 < k) (hz : z^k = 1) : Cert n u z := by
  let t : K n := ⟨z,hm⟩
  have ht : t^k = 1 := by apply Subtype.ext; simpa [t] using hz
  refine ⟨h,t,rfl,unitInt hk ht,fun σ => ?_⟩
  rw [hu,Nat.cast_one]
  apply le_of_eq
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').mp
  rw [← norm_pow,← map_pow,ht,map_one,norm_one,one_pow]

theorem Cert.plus (h : Cert n u z) (g : Cert n v w) : Cert n (add u v) (z+w) := by
  obtain ⟨t,rfl,ht,bt⟩ := h.lift
  obtain ⟨s,rfl,hs,bs⟩ := g.lift
  refine ⟨h.good.plus g.good,t+s,by simp,ht.add hs,fun σ => ?_⟩
  rw [map_add]
  exact (norm_add_le _ _).trans (by simpa only [add,Nat.cast_add] using add_le_add (bt σ) (bs σ))

theorem Cert.minus (h : Cert n u z) (g : Cert n v w) : Cert n (sub u v) (z-w) := by
  obtain ⟨t,rfl,ht,bt⟩ := h.lift
  obtain ⟨s,rfl,hs,bs⟩ := g.lift
  refine ⟨h.good.minus g.good,t-s,by simp,ht.sub hs,fun σ => ?_⟩
  rw [map_sub]
  exact (norm_sub_le _ _).trans (by simpa only [sub,neg,add,Nat.cast_add] using add_le_add (bt σ) (bs σ))

theorem Cert.times (h : Cert n u z) (g : Cert n v w) : Cert n (mul u v) (z*w) := by
  obtain ⟨t,rfl,ht,bt⟩ := h.lift
  obtain ⟨s,rfl,hs,bs⟩ := g.lift
  refine ⟨h.good.product g.good,t*s,by simp,ht.mul hs,fun σ => ?_⟩
  rw [map_mul,norm_mul]
  simpa only [mul,Nat.cast_mul] using mul_le_mul (bt σ) (bs σ) (norm_nonneg _) (Nat.cast_nonneg _)

def intCode (x : ℤ) := sub (num x.toNat) (num (-x).toNat)

theorem certInt (n : ℕ) (x : ℤ) : Cert n (intCode x) (x:ℂ) := by
  have he : (x.toNat:ℂ) - ((-x).toNat:ℂ) = x := by exact_mod_cast (show (x.toNat:ℤ) - (-x).toNat = x by omega)
  exact he ▸ (certNum n x.toNat).minus (certNum n (-x).toNat)

theorem certPhase (hn : 0 < n) (i : ℕ) : Cert n (phase n i) (root n ^ i) := by
  apply certUnit (goodPhase hn i) rfl (pow_mem (memRoot hn) _) hn
  rw [← pow_mul,Nat.mul_comm,pow_mul,(primitiveRoot hn).pow_eq_one,one_pow]

theorem certI (hn : 0 < n) : Cert n imag Complex.I :=
  certUnit goodImag rfl (memI hn) (by decide : 0 < 4) Complex.I_pow_four

