import LeafHeightBase
namespace Rectangles.LeafHeight
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {M : Submonoid ℂ} {S T : Set ℂ} {x y z : ℂ} {n k c d : ℕ}

variable {ι : Type} {v : ι → ℂ}
open MvPolynomial


theorem reduce (v : ι → ℂ) {S : Set ℂ} (hs : S.Finite) :
    ∃ (T : Set ℂ) (u : ℂ) (k : ℕ), T.Finite ∧ u ≠ 0 ∧
      LinearIndependent (Base v) (fun t : T => (t:ℂ)) ∧ ∀ s ∈ S, Len (monos v) T k (u*s) := by
  by_cases h : LinearIndependent (Base v) (fun s : S => (s:ℂ))
  · exact ⟨S,1,1,hs,one_ne_zero,h,fun s hx => by rw [one_mul]; exact .gen hx⟩
  rw [linearIndependent_iff_eq_zero_of_smul_mem_span] at h
  push Not at h
  obtain ⟨a,r,hr,hn⟩ := h
  let T := S \ {(a:ℂ)}
  have hsub : T ⊂ S :=
    (Set.ssubset_iff_of_subset Set.sdiff_subset).mpr ⟨a,a.property,fun hh => hh.2 rfl⟩
  have ht := hs.subset hsub.1
  have he (s) (h : s ∈ S) : (r:ℂ)*s ∈ Submodule.span (Base v) T := by
    change r • s ∈ _
    by_cases ha : s = a
    · rw [ha]
      refine Submodule.span_mono ?_ hr
      rintro _ ⟨t,hh,rfl⟩
      exact ⟨t.property,fun eq => hh.2 (Subtype.ext eq)⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h,ha⟩)
  obtain ⟨k,hk⟩ := uniform hs (f:=fun s => (r:ℂ)*s) fun s hh => spanLen (he s hh)
  obtain ⟨U,u,l,hu,hne,hli,hl⟩ := reduce v ht
  refine ⟨U,u*(r:ℂ),k*l,hu,mul_ne_zero hne (by exact_mod_cast hn),hli,fun s h => ?_⟩
  rw [mul_assoc]
  exact (hk _ h).map u hl
termination_by S.ncard
decreasing_by exact Set.ncard_lt_ncard hsub hs

theorem coefficients [Fintype S] (h : Len (monos v) S n x) :
    ∃ f : S → MvPolynomial ι ℤ, (∑ i : S, aeval v (f i)*(i:ℂ)) = x ∧
      ∀ i j, ((f i).coeff j).natAbs ≤ n := by
  induction h with
  | zero => exact ⟨fun _ => 0,by simp,by simp⟩
  | @gen a ha =>
    refine ⟨fun i => if i = ⟨a,ha⟩ then 1 else 0,?_,?_⟩
    · simp [ite_mul]
    intro i j
    dsimp only
    split <;> simp [coeff_one]
    split <;> simp
  | add _ _ h₁ h₂ =>
    obtain ⟨f,rfl,hf⟩ := h₁
    obtain ⟨g,rfl,hg⟩ := h₂
    exact ⟨fun i => f i + g i,by simp [add_mul,sum_add_distrib],fun i j => by
      simpa using (Int.natAbs_add_le ((f i).coeff j) ((g i).coeff j)).trans
        (Nat.add_le_add (hf i j) (hg i j))⟩
  | neg _ ih =>
    obtain ⟨f,rfl,hf⟩ := ih
    exact ⟨fun i => -f i,by simp,by simpa using hf⟩
  | shift hb _ ih =>
    obtain ⟨k,rfl⟩ := hb
    obtain ⟨f,rfl,hf⟩ := ih
    refine ⟨fun i => monomial k 1*f i,by simp [mul_sum,mul_assoc],fun i j => ?_⟩
    rw [coeff_monomial_mul']
    split
    · rw [one_mul]; apply hf
    · simp
  | mono h _ ih =>
    obtain ⟨f,rfl,hf⟩ := ih
    exact ⟨f,rfl,fun i j => (hf i j).trans h⟩

