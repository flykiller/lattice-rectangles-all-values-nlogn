import LeafHeightCoeff
namespace Rectangles.LeafHeight
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {M : Submonoid ℂ} {S T : Set ℂ} {x y z : ℂ} {n k c d : ℕ}

variable {ι : Type} {v : ι → ℂ}
open MvPolynomial


theorem ratioLen (hv : AlgebraicIndependent ℤ v) [Fintype S]
    (hi : LinearIndependent (Base v) (fun s : S => (s:ℂ)))
    {a : ℤ} {b : ℕ} (hc : Nat.Coprime b a.natAbs)
    (hx : Len (monos v) S n x) (hy : Len (monos v) S k y) (hn : x ≠ 0)
    (he : (a:ℂ)*x = (b:ℂ)*y) : b ≤ n := by
  obtain ⟨f,hf,hb⟩ := coefficients hx
  obtain ⟨g,hg,_⟩ := coefficients hy
  let p := fun i => C a * f i - C (b:ℤ) * g i
  have hh : ∑ i : S, hv.aevalEquiv (p i) • (i:ℂ) = 0 := by
    simp only [Algebra.smul_def,AlgebraicIndependent.algebraMap_aevalEquiv,p,map_sub,map_mul,
      map_intCast,map_natCast,eq_intCast,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,hf,hg,he,sub_self]
  have hu : ∃ (i : S) (j : ι →₀ ℕ), (f i).coeff j ≠ 0 := by
    apply Classical.byContradiction
    intro h
    push Not at h
    apply hn
    rw [← hf]
    apply sum_eq_zero
    intro i _
    have hf' : f i = 0 := MvPolynomial.ext _ _ fun j ↦ by simpa using h i j
    rw [hf',map_zero,zero_mul]
  obtain ⟨i,j,hj⟩ := hu
  have hl := linearIndependent_iff'.mp hi univ (fun i => hv.aevalEquiv (p i)) hh i (mem_univ i)
  have heq : p i = 0 := hv.aevalEquiv.injective (by rw [hl,map_zero])
  have hd := congrArg (fun q : MvPolynomial ι ℤ ↦ q.coeff j) (sub_eq_zero.mp heq)
  rw [coeff_C_mul,coeff_C_mul] at hd
  have hdv : b ∣ a.natAbs * ((f i).coeff j).natAbs := by
    rw [← Int.natAbs_mul,hd,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right _ _
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hj) (hc.dvd_of_dvd_mul_left hdv)).trans (hb i j)

theorem rateRatio (hv : AlgebraicIndependent ℤ v) {a : ℤ} {b : ℕ}
    (hc : Nat.Coprime b a.natAbs) (hx : Rate (monos v) c x) (hy : Rate (monos v) c y)
    (hn : x ≠ 0) (he : (a:ℂ)*x = (b:ℂ)*y) : b ≤ c := by
  obtain ⟨S,u,hs,hu⟩ := hx
  obtain ⟨T,t,ht,ht'⟩ := hy
  obtain ⟨U,z,l,hU,hz,hi,hl⟩ := reduce v (hs.union ht)
  let := hU.fintype
  have hp (i : ℕ) : b^i ≤ (u*l)*c^i := by
    rw [mul_right_comm u]
    have hco : Nat.Coprime (b^i) (a^i).natAbs := by rw [Int.natAbs_pow]; exact hc.pow .. 
    refine ratioLen hv hi hco ((hu i).map z (fun s h => hl s (Or.inl h)))
      ((ht' i).map z (fun s h => hl s (Or.inr h))) (mul_ne_zero hz (pow_ne_zero _ hn)) ?_
    push_cast
    rw [mul_left_comm _ z,mul_left_comm _ z,← mul_pow,← mul_pow,he]
  by_contra! h
  by_cases hc0 : c = 0
  · have := hp 1
    simp [hc0] at this
    omega
  have ha : (0:ℝ) < c := by positivity
  obtain ⟨i,hi'⟩ := pow_unbounded_of_one_lt (↑(u*l:ℕ):ℝ)
    (show (1:ℝ) < b/c from (one_lt_div ha).mpr (by exact_mod_cast h))
  rw [div_pow,lt_div_iff₀ (by positivity)] at hi'
  exact (not_le.mpr hi') (by exact_mod_cast hp i)

theorem denominator (hv : AlgebraicIndependent ℤ v) {a : ℤ} {b : ℕ}
    (hc : Nat.Coprime b a.natAbs) (hx : Ht (monos v) c x)
    (he : (b:ℂ)*x = a) : b ≤ c := by
  obtain ⟨t,ht,hu,hw⟩ := hx
  apply rateRatio hv hc hu hw ht
  rw [← he]
  ring

