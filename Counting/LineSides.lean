import LinePrefix
noncomputable section
namespace Rectangles.Analysis.Line
open Finset
def scale (z : ℂ) : ℝ := 2^Nat.log 2 ⌊pivot z⌋₊

theorem scaleBounds (z : ℂ) : 0 < scale z ∧ scale z ≤ pivot z ∧ pivot z < 2*scale z := by
  have he : 1 ≤ pivot z := le_max_left _ _
  have hn : 1 ≤ ⌊pivot z⌋₊ := Nat.le_floor (by simpa using he)
  refine ⟨by unfold scale; positivity,le_trans ?_ (Nat.floor_le (by linarith)),?_⟩
  · unfold scale; exact_mod_cast Nat.pow_log_le_self 2 (show ⌊pivot z⌋₊ ≠ 0 by omega)
  · refine (Nat.lt_floor_add_one _).trans_le ?_
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊pivot z⌋₊
    rw [pow_succ,mul_comm] at ht
    unfold scale
    exact_mod_cast (show ⌊pivot z⌋₊ + 1 ≤ _ from ht)

def pick (α β : ℂ) (n : ℕ) := min n (round (-(α/β).re)).toNat
def shift (α β : ℂ) (m : ℕ) := α/β + m

theorem clamp (α β : ℂ) (n : ℕ) :
    let m := pick α β n
    m ≤ n ∧ (m < n → -1/2 ≤ (shift α β m).re) ∧
      (0 < m → -1/2 ≤ (-shift α β m).re) := by
  let k := round (-(α/β).re)
  let m := pick α β n
  have ha := abs_le.mp (abs_sub_round (-(α/β).re))
  have hm : m = min n k.toNat := rfl
  change m ≤ n ∧ _ ∧ _
  refine ⟨min_le_left _ _,?_,?_⟩
  · intro h
    change m < n at h
    have hh : (k:ℝ) ≤ m := by exact_mod_cast (show k ≤ (m:ℤ) by omega)
    rw [shift,Complex.add_re,Complex.natCast_re]
    change -1/2 ≤ (α/β).re + (m:ℝ)
    unfold k at hh
    linarith [ha.1,ha.2]
  · intro h
    change 0 < m at h
    have hh : (m:ℝ) ≤ k := by exact_mod_cast (show (m:ℤ) ≤ k by omega)
    rw [shift,Complex.neg_re,Complex.add_re,Complex.natCast_re]
    change -1/2 ≤ -((α/β).re + (m:ℝ))
    unfold k at hh
    linarith [ha.1,ha.2]

def atIndex (α β c e : ℂ) (d k : ℕ) := (c+e*k) * ((α+β*k)^d)⁻¹
def lineSum (α β c e : ℂ) (d n : ℕ) := ∑ k ∈ range (n+1), atIndex α β c e d k

theorem decompose (α β c e : ℂ) (hβ : β ≠ 0) (d : ℕ) {n m : ℕ} (hm : m ≤ n) :
    lineSum α β c e d n = exactSide (-shift α β m) (-β) (c+e*m) (-e) d m +
      atIndex α β c e d m + exactSide (shift α β m) β (c+e*m) e d (n-m) := by
  let f := atIndex α β c e d
  have he : lineSum α β c e d n =
      (∑ i ∈ range m, f (m-1-i)) + f m + ∑ i ∈ range (n-m), f (m+1+i) := by
    rw [sum_range_reflect,← sum_range_succ,← sum_range_add,show m+1+(n-m) = n+1 by omega]
    rfl
  rw [he]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro i hi
    have hh : i ≤ m-1 := by have := mem_range.mp hi; omega
    unfold f atIndex shift
    rw [Nat.cast_sub hh,Nat.cast_sub (by have := mem_range.mp hi; omega : 1 ≤ m)]
    push_cast
    congr 1
    · ring
    · congr 2
      field_simp
      ring
  · apply sum_congr rfl
    intro i _
    unfold f atIndex shift
    push_cast
    congr 1
    · ring
    · congr 2
      field_simp
      ring

def lineRead (R : ℝ) (α β c e : ℂ) (d n : ℕ) :=
  let m := pick α β n
  let z := shift α β m
  side (scale (-z)) R (-z) (-β) (c+e*m) (-e) d m +
    atIndex α β c e d m + side (scale z) R z β (c+e*m) e d (n-m)

theorem sideUniform {R η : ℝ} (hr : 1 ≤ R) (hη : 0 < η) (z β c e : ℂ) (d n : ℕ)
    (hz : 0 < n → -1/2 ≤ z.re)
    (hw : ∀ i < n, ‖c+e*((i+1:ℕ):ℂ)‖ ≤ 1)
    (hp : ∀ i < n, η ≤ ‖β*(z+((i+1:ℕ):ℂ))‖) :
    ‖side (scale z) R z β c e d n - exactSide z β c e d n‖ ≤
      2*(1/(2*R))^94 * (n*(2/η)^d) := by
  by_cases hn : n = 0
  · simp [hn,side,exactSide,readEq]
  obtain ⟨hl,hu,_⟩ := scaleBounds z
  refine (sideBound hl hr hu (hz (by omega)) _ _ _ d n hw).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum (g := fun _ => (2/η)^d) ?_).trans_eq (by simp)
  intro i hi
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div₀ (by norm_num) le_rfl hη (hp i (mem_range.mp hi))) _

theorem lineError {R η : ℝ} (hr : 1 ≤ R) (hη : 0 < η) (α β c e : ℂ) (hβ : β ≠ 0)
    (d n : ℕ) (hw : ∀ i : ℕ, i ≤ n → ‖c+e*i‖ ≤ 1) (hp : ∀ i : ℕ, i ≤ n → η ≤ ‖α+β*i‖) :
    ‖lineRead R α β c e d n - lineSum α β c e d n‖ ≤
      2*(1/(2*R))^94 * (n*(2/η)^d) := by
  let m := pick α β n
  let z := shift α β m
  obtain ⟨hm,ha,hb⟩ := clamp α β n
  change m ≤ n at hm
  have hl := sideUniform hr hη (-z) (-β) (c+e*m) (-e) d m hb
    (by
      intro i hi
      have ht := hw (m-(i+1)) (by omega)
      rw [Nat.cast_sub (by omega : i+1 ≤ m)] at ht
      rw [show c+e*(m:ℂ)+ -e*((i+1:ℕ):ℂ) = c+e*((m:ℂ)-((i+1:ℕ):ℂ)) by ring]
      exact ht)
    (by
      intro i hi
      have ht := hp (m-(i+1)) (by omega)
      rw [Nat.cast_sub (by omega : i+1 ≤ m)] at ht
      rw [show -β*(-z+((i+1:ℕ):ℂ)) = α+β*((m:ℂ)-((i+1:ℕ):ℂ)) by
        unfold z shift; field_simp; ring]
      exact ht)
  have hu := sideUniform hr hη z β (c+e*m) e d (n-m) (fun h => ha (by change m < n; omega))
    (by
      intro i hi
      have ht := hw (m+(i+1)) (by omega)
      rw [Nat.cast_add,mul_add,← add_assoc] at ht
      exact ht)
    (by
      intro i hi
      have ht := hp (m+(i+1)) (by omega)
      rw [Nat.cast_add] at ht
      rw [show β*(z+((i+1:ℕ):ℂ)) = α+β*((m:ℂ)+((i+1:ℕ):ℂ)) by
        unfold z shift; field_simp; ring]
      exact ht)
  rw [decompose α β c e hβ d hm,lineRead]
  rw [add_sub_add_comm,add_sub_add_right_eq_sub]
  exact (norm_add_le_of_le hl hu).trans_eq (by rw [Nat.cast_sub hm]; ring)

#print axioms lineError
end Rectangles.Analysis.Line
