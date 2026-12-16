import MatrixShape

namespace Rectangles.Analysis.Digits.Fast.Catalogue.Mass
open Line Finset Polynomial
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem allBut (f : ℕ → ℕ) (j : J) :
    (radii.map fun y => if y = radius j then 1 else f y).prod =
    ∏ t ∈ rest j, f (radius t) := by
  rw [← unroll,List.map_ofFn,Fin.prod_ofFn,rest,← filter_ne',prod_filter]
  apply prod_congr rfl
  intro t _
  simp [injective.eq_iff]

theorem numCast (j : J) :
    (num (radius j):ℚ) = ((base:ℚ) + radius j) *
      ∏ t ∈ rest j, ((base:ℚ)^2 + (radius t:ℚ)^2) := by
  rw [num,allBut (fun y => base*base + y*y) j]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_prod,sq]

theorem gapCast (a b : ℕ) :
    (((a-b)+(b-a):ℕ):ℚ) = |(b:ℚ)-a| := by
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem divCast (j : J) :
    (div (radius j):ℚ) = 2*(radius j:ℚ) *
      ∏ t ∈ rest j, |(radius t:ℚ)^2 - (radius j:ℚ)^2| := by
  rw [div,allBut (fun y => (radius j*radius j-y*y)+(y*y-radius j*radius j)) j]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_prod,gapCast,sq]

theorem divPositive (j : J) : 0 < div (radius j) := by
  rw [div,allBut (fun y => (radius j*radius j-y*y)+(y*y-radius j*radius j)) j]
  refine Nat.mul_pos (Nat.mul_pos (by decide) (positive j)) (Finset.prod_pos ?_)
  intro t ht
  have hn := injective.ne (mem_erase.mp ht).1
  rcases hn.lt_or_gt with h|h
  · have := Nat.mul_self_lt_mul_self h
    omega
  · have := Nat.mul_self_lt_mul_self h
    omega

theorem denom (j : J) (b : Bool) :
    |(den (paired j b):ℚ)| = (div (radius j):ℚ) := by
  have hb : (base:ℚ) ≠ 0 := by unfold base; norm_num
  have h₁ : ∀ a : ℚ, (base:ℚ) * (a / base) = a := fun a => mul_div_cancel₀ _ hb
  have h₂ : ∀ a : ℚ, (base:ℚ)^2 * (a / base)^2 = a^2 := by
    intro a
    rw [← mul_pow,h₁]
  rw [divCast,polyDen,shape]
  simp only [eval_mul,eval_C,last,eval_add,eval_X,h₁,eval_prod,alt,eval_sub,eval_pow,h₂,
    square,abs_mul,abs_neg_one_pow,one_mul,abs_prod,← two_mul,abs_two,signed]
end Rectangles.Analysis.Digits.Fast.Catalogue.Mass
