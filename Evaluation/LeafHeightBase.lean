import LeafHeightRate
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
namespace Rectangles.LeafHeight
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {M : Submonoid ℂ} {S T : Set ℂ} {x y z : ℂ} {n k c d : ℕ}

variable {ι : Type} {v : ι → ℂ}
open MvPolynomial


abbrev Base (v : ι → ℂ) := Algebra.adjoin ℤ (Set.range v)
def monos (v : ι → ℂ) : Submonoid ℂ where
  carrier := Set.range fun i : ι →₀ ℕ => MvPolynomial.aeval v (monomial i (1:ℤ))
  one_mem' := ⟨0,by change aeval v (1 : MvPolynomial ι ℤ) = 1; rw [map_one]⟩
  mul_mem' := by
    rintro a b ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨i+j,by rw [← map_mul,monomial_mul_monomial,one_mul]⟩

theorem baseLen (hx : x ∈ Base v) : ∃ n, Len (monos v) {1} n x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    have hh : v i ∈ monos v := ⟨Finsupp.single i 1,aeval_X v i⟩
    exact ⟨1,by simpa using (Len.gen (S:={(1:ℂ)}) (x:=1) rfl).shift hh⟩
  | algebraMap a =>
    have hu : ∀ i : ℕ, Len (monos v) {1} i (↑i:ℂ) := fun i => by
      simpa using (Len.gen (M:=monos v) (S:={(1:ℂ)}) (x:=1) rfl).times i
    rw [algebraMap_int_eq]
    cases a with
    | ofNat i => exact ⟨i,by simpa using hu i⟩
    | negSucc i => exact ⟨i+1,by simpa using (hu (i+1)).neg⟩
  | add x y _ _ h g =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := g
    exact ⟨_,hi.add hj⟩
  | mul x y _ _ h g =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := g
    exact ⟨_,by simpa [mix] using hi.prod hj⟩

theorem spanLen (hx : x ∈ Submodule.span (Base v) S) :
    ∃ n, Len (monos v) S n x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1,.gen hx⟩
  | zero => exact ⟨0,.zero⟩
  | add _ _ _ _ h g =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := g
    exact ⟨_,hi.add hj⟩
  | smul a x _ h =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := baseLen a.property
    change ∃ n, Len _ _ n ((a:ℂ)*x)
    rw [mul_comm]
    refine ⟨j*i,hj.map x ?_⟩
    rintro y rfl
    rwa [mul_one]

theorem integralRate (h : IsIntegral (Base v) x) : ∃ c, Rate (monos v) c x := by
  obtain ⟨S,hs,he⟩ := Submodule.fg_def.mp h.fg_adjoin_singleton
  have hh (t) (ht : t ∈ S) : x*t ∈ Submodule.span (Base v) S := by
    have hu := Submodule.subset_span (R:=Base v) ht
    rw [he] at hu ⊢
    exact (Algebra.adjoin (Base v) {x}).mul_mem (Algebra.subset_adjoin rfl) hu
  obtain ⟨c,hc⟩ := uniform hs (f:=fun t => x*t) fun t ht => spanLen (hh _ ht)
  obtain ⟨a,ha⟩ := spanLen (show (1:ℂ) ∈ Submodule.span (Base v) S by
    rw [he]; exact (Algebra.adjoin (Base v) {x}).one_mem)
  refine ⟨c,S,a,hs,fun i => ?_⟩
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [pow_succ c,← mul_assoc,pow_succ' x]
    exact ih.map x hc

theorem finiteHt (hv : IsTranscendenceBasis ℤ v) (x : ℂ) :
    ∃ c, 1 ≤ c ∧ Ht (monos v) c x := by
  obtain ⟨a,ha,hi⟩ := (hv.isAlgebraic.1 x).exists_integral_multiple
  obtain ⟨b,hb⟩ := integralRate hi
  obtain ⟨c,hc⟩ := integralRate (v:=v) (x:=(a:ℂ)) (isIntegral_algebraMap)
  exact ⟨b+c+1,by omega,a,by exact_mod_cast ha,hc.mono (by omega),hb.mono (by omega)⟩

