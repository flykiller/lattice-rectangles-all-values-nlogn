import Rows
noncomputable section
namespace Rectangles.Analysis.Poles
open Finset
open scoped Classical

def roots (d : ℕ) := (range d).image (fun i => root d ^ i)
def wave (r : ℂ) (k : ℕ) := (r⁻¹)^k

theorem primitiveRoot {d : ℕ} (hd : 0 < d) : IsPrimitiveRoot (root d) d :=
  Complex.isPrimitiveRoot_exp d hd.ne'

theorem rootInj {d : ℕ} (hd : 0 < d) :
    Set.InjOn (fun i => root d ^ i) (↑(range d) : Set ℕ) :=
  fun _ hi _ hj e => (primitiveRoot hd).pow_inj (mem_range.mp hi) (mem_range.mp hj) e

theorem rootMem {d : ℕ} (hd : 0 < d) (r : ℂ) : r ∈ roots d ↔ r^d = 1 := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [roots,mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    rw [← pow_mul,Nat.mul_comm,pow_mul,(primitiveRoot hd).pow_eq_one,one_pow]
  · intro h
    obtain ⟨i,hi,e⟩ := (primitiveRoot hd).eq_pow_of_pow_eq_one h
    exact ⟨i,mem_range.mpr hi,e⟩

theorem rootNZ {d : ℕ} (hd : 0 < d) {r : ℂ} (hr : r ∈ roots d) : r ≠ 0 := by
  intro h
  have he := (rootMem hd _).mp hr
  rw [h,zero_pow hd.ne'] at he
  exact zero_ne_one he

theorem characterSum {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (∑ r ∈ roots d, wave r k) = if d ∣ k then (d : ℂ) else 0 := by
  rw [roots,sum_image (rootInj hd)]
  have he (i : ℕ) : wave (root d ^ i) k = ((root d ^ k)⁻¹)^i := by
    rw [wave,inv_pow,inv_pow,← pow_mul,← pow_mul,Nat.mul_comm]
  simp_rw [he]
  by_cases h : d ∣ k
  · rw [ite_eq_left h,((primitiveRoot hd).pow_eq_one_iff_dvd k).mpr h]
    simp
  · rw [ite_eq_right h]
    have hn : (root d ^ k)⁻¹ ≠ 1 :=
      fun g => h ((primitiveRoot hd).dvd_of_pow_eq_one _ (inv_eq_one.mp g))
    have hg := geom_sum_mul ((root d ^ k)⁻¹) d
    rw [inv_pow,← pow_mul,Nat.mul_comm,pow_mul,(primitiveRoot hd).pow_eq_one,
        one_pow,inv_one,sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hn)

theorem commonRoots {a j : ℕ} (ha : 0 < a) (hj : 0 < j) :
    roots a ∩ roots j = roots (a.gcd j) := by
  ext r
  rw [mem_inter,rootMem ha,rootMem hj,rootMem (Nat.gcd_pos_of_pos_left j ha)]
  exact pow_gcd_eq_one.symm

def rowPower (p j : ℕ) (z : ℂ) := ∑ k ∈ Icc 1 j, (k : ℂ)^p * z^k

theorem rootRow {j : ℕ} (hj : 0 < j) (p : ℕ) (r : ℂ) :
    (∑ u ∈ roots j, rowPower p j (r/u)) = (j:ℂ)^p * r^j * j := by
  unfold rowPower
  rw [sum_comm]
  have he (k : ℕ) :
      (∑ u ∈ roots j, (k:ℂ)^p * (r/u)^k) =
        (k:ℂ)^p * r^k * (if j ∣ k then (j:ℂ) else 0) := by
    rw [← characterSum hj k,mul_sum]
    apply sum_congr rfl
    intro u _
    rw [wave,div_eq_mul_inv,mul_pow,mul_assoc]
  simp_rw [he]
  rw [sum_eq_single_of_mem j (mem_Icc.mpr ⟨hj,le_rfl⟩),ite_eq_left (dvd_refl _)]
  intro k hk hkj
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have hn : ¬ j ∣ k := fun h => hkj (le_antisymm hu (Nat.le_of_dvd hl h))
  rw [ite_eq_right hn,mul_zero]

def cubic (z : ℂ) := z*(1+z)/(1-z)^3

theorem regularRows {z : ℂ} (hz : z ≠ 1) (j : ℕ) :
    rowPower 0 j z = geom z * (1-z^j) ∧
    rowPower 1 j z = moment z * (1-z^j) - j*z^j*geom z ∧
    rowPower 2 j z = cubic z * (1-z^j) - z^j*(2*j*moment z + (j:ℂ)^2*geom z) := by
  have he : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  induction j with
  | zero => simp [rowPower]
  | succ j ih =>
    have step (p : ℕ) : rowPower p (j+1) z = rowPower p j z + ((j+1:ℕ):ℂ)^p*z^(j+1) :=
      sum_Icc_succ_top (by omega) _
    rw [step,step 1,step 2,ih.1,ih.2.1,ih.2.2,pow_succ z j]
    push_cast
    unfold cubic geom moment
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem singularRows (j : ℕ) :
    rowPower 0 j 1 = j ∧
    rowPower 1 j 1 = (j:ℂ)*(j+1)/2 ∧
    rowPower 2 j 1 = (j:ℂ)*(j+1)*(2*j+1)/6 := by
  induction j with
  | zero => simp [rowPower]
  | succ j ih =>
    have step (p : ℕ) : rowPower p (j+1) 1 = rowPower p j 1 + ((j+1:ℕ):ℂ)^p*1^(j+1) :=
      sum_Icc_succ_top (by omega) _
    rw [step,step 1,step 2,ih.1,ih.2.1,ih.2.2,one_pow]
    push_cast
    refine ⟨?_,?_,?_⟩ <;> ring
end Rectangles.Analysis.Poles
