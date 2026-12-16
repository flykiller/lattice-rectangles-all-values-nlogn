import FastBudget
noncomputable section
namespace Rectangles.Analysis.Digits.Fast.Blue
open Finset Radix
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {m n i k : ℕ} {ω z : ℂ}

def padded (n : ℕ) (x : ℕ → ℂ) (i : ℕ) := if i < n then x i else 0

def product (m : ℕ) (ω : ℂ) (x y : ℕ → ℂ) (t : ℕ) :=
  ((2^m : ℕ) : ℂ)⁻¹ *
    dft m ω⁻¹ (fun s => dft m ω x s * dft m ω y s) t

theorem productSpec (h : IsPrimitiveRoot ω (2^m)) (x y : ℕ → ℂ) (ht : k < 2^m) :
    product m ω x y k =
      ∑ i ∈ range (2^m), ∑ j ∈ range (2^m),
        if (i+j) % 2^m = k then x i * y j else 0 := by
  let M := 2^m
  have hn : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by unfold M; positivity)
  conv_rhs => rw [sum_comm]
  unfold product dft
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hx (s : ℕ) :
      (M:ℂ)⁻¹ * (x i * (ω^s)^i * (y j * (ω^s)^j) * (ω⁻¹^k)^s) =
      (M:ℂ)⁻¹ * (x i * y j) * (ω^(i+j) / ω^k)^s := by
    rw [inv_pow,inv_pow,div_pow,div_eq_mul_inv,← pow_mul ω s i,← pow_mul ω s j,
      mul_comm s i,mul_comm s j,pow_mul,pow_mul,pow_add,mul_pow]
    ring
  dsimp only [M] at hx
  simp_rw [hx]
  rw [← mul_sum,orthogonal h ht]
  split
  · change (M:ℂ)⁻¹ * (x i * y j) * M = _
    field_simp
  · ring

theorem middle (h : IsPrimitiveRoot ω (2^m)) (hn : 2*n ≤ 2^m) (hk : k < n)
    (x y : ℕ → ℂ) :
    product m ω (padded n x) y (n+k) =
      ∑ i ∈ range n, x i * y (n+k-i) := by
  rw [productSpec h _ _ (show n+k < 2^m by omega)]
  symm
  refine sum_subset_zero_on_sdiff (s₁ := range n) (s₂ := range (2^m))
    (range_mono (by omega)) ?_ ?_
  · intro i hi
    have hh := mem_sdiff.mp hi
    have hni : ¬ i < n := fun a => hh.2 (mem_range.mpr a)
    simp [padded,hni]
  · intro i hi
    have hi' := mem_range.mp hi
    rw [sum_eq_single_of_mem (n+k-i) (mem_range.mpr (by omega))]
    · rw [Nat.add_sub_of_le (by omega : i ≤ n+k),Nat.mod_eq_of_lt (by omega : n+k < 2^m)]
      simp [padded,hi']
    · intro j hj hne
      have hj' := mem_range.mp hj
      have he : (i+j)%2^m ≠ n+k := by
        by_cases hu : i+j < 2^m
        · rw [Nat.mod_eq_of_lt hu]; omega
        · rw [Nat.mod_eq_sub_mod (by omega : 2^m ≤ i+j),
            Nat.mod_eq_of_lt (by omega : i+j-2^m < 2^m)]
          omega
      simp only [ite_eq_right he]

def level (n : ℕ) := Nat.clog 2 (2*n)

def transform (n : ℕ) (z : ℂ) (x : ℕ → ℂ) (k : ℕ) :=
  let m := level n
  let a := fun i => x i * z^(i^2)
  let b := fun j : ℕ => (z^(j^2+n^2))⁻¹
  z^(k^2) * product m (root (2^m)) (padded n a) b (n+k)

theorem chirp (hz : z^(2*n) = 1) (hi : i < n) (k : ℕ) :
    z^(i^2) * z^(k^2) = z^(2*k*i) * z^((n+k-i)^2+n^2) := by
  let j := n+k-i
  have he : i+j = n+k := by unfold j; omega
  have hu : i^2+k^2+2*n*j = 2*k*i+(j^2+n^2) := by
    nlinarith only [congrArg (fun t : ℕ => t^2) he,
      congrArg (fun t : ℕ => t*i) he,congrArg (fun t : ℕ => t*n) he]
  rw [← pow_add,← pow_add,← hu,pow_add z (i^2+k^2),pow_mul z (2*n),hz,one_pow,mul_one]

theorem transformSpec (hz : z^(2*n) = 1) (hk : k < n) (x : ℕ → ℂ) :
    transform n z x k = ∑ i ∈ range n, x i * ((z^2)^k)^i := by
  have hp := Nat.le_pow_clog (by decide : 1 < 2) (2*n)
  have hn : z ≠ 0 := by
    intro he
    rw [he,zero_pow (by omega : 2*n ≠ 0)] at hz
    exact zero_ne_one hz
  simp only [transform]
  rw [middle (Poles.primitiveRoot (show 0 < 2^level n by positivity)) hp hk,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← pow_mul,← pow_mul]
  have hc := chirp hz (mem_range.mp hi) k
  rw [← mul_assoc,show z^(k^2)*(x i*z^(i^2)) = x i*(z^(i^2)*z^(k^2)) by ring,hc]
  field_simp
  ring

theorem lengthBound (hn : 0 < n) : 2*n ≤ 2^level n ∧ 2^level n ≤ 4*n := by
  have hp : 0 < level n := Nat.clog_pos (by decide) (by omega)
  have hl := Nat.pow_pred_clog_lt_self 2 (show 1 < 2*n by omega)
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  rw [← Nat.succ_pred_eq_of_pos hp,pow_succ]
  unfold level
  omega

end Rectangles.Analysis.Digits.Fast.Blue
