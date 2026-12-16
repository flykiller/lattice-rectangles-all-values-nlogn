import FastSeedInteger
import PrecisionRule
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

namespace Rectangles.Analysis.Seeds
open Finset
set_option maxHeartbeats 450000



noncomputable section

def summand (b j : ℕ) : ℝ := (-1)^j * (1/(b:ℝ))^(2*j+1) / ↑(2*j+1)

theorem tail (k b : ℕ) (hb : 2 ≤ b) :
    |Real.arctan (1/(b:ℝ)) - ∑ j ∈ range k, summand b j| ≤ 2/(2:ℝ)^(2*k) := by
  have hp : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hx : 1/(b:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp
  have ha : HasSum (summand b) (Real.arctan (1/(b:ℝ))) :=
    Real.hasSum_arctan (by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; linarith)
  have hg := (hasSum_geometric_of_lt_one (r:=(1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left ((1/2:ℝ)^(2*k))
  rw [← Real.norm_eq_abs]
  refine (((hasSum_nat_add_iff' k).mpr ha).norm_le_of_bounded hg ?_).trans_eq ?_
  · intro j
    rw [summand,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
      one_mul,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),← pow_add]
    refine le_trans (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ 2*(j+k)+1 by omega))) ?_
    exact (pow_le_pow_left₀ (by positivity) hx _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  · rw [one_div_pow]
    norm_num
    ring

theorem floorBound (D q : ℕ) (hd : 0 < D) (hq : 0 < q) :
    |(↑(D/q) : ℝ)/D - 1/q| ≤ 1/D := by
  have a : (↑(D/q):ℝ)*q ≤ D := by exact_mod_cast Nat.div_mul_le_self D q
  have b : (D:ℝ) ≤ (↑(D/q):ℝ)*q + q := by
    exact_mod_cast (show D ≤ D/q*q+q by have := Nat.mod_add_div' D q; have := Nat.mod_lt D hq; omega)
  rw [abs_le]
  have d : 0 < (D:ℝ) := by positivity
  have t : 0 < (q:ℝ) := by positivity
  constructor
  · rw [le_sub_iff_add_le,← sub_eq_neg_add,sub_le_iff_le_add,← add_div,
        div_le_div_iff₀ t d]
    linarith
  · rw [sub_le_iff_le_add,← sub_le_iff_le_add',← sub_div,div_le_div_iff₀ d t]
    nlinarith

theorem arcInvariant (b D k : ℕ) (hb : 2 ≤ b) (hd : 0 < D) :
    let a := arc b D k
    a.power = b^(2*k+1) ∧ a.sign = (-1)^k ∧
    |(a.acc:ℝ)/D - ∑ j ∈ range k, summand b j| ≤ k*(1/(D:ℝ)) := by
  induction k with
  | zero => simp [arc]
  | succ k ih =>
    obtain ⟨hp,hs,he⟩ := ih
    have step : arc b D (k+1) =
        ⟨(arc b D k).power*b*b,-(arc b D k).sign,
          (arc b D k).acc+(arc b D k).sign*(↑(D / ((arc b D k).power*(2*k+1))) : ℤ)⟩ :=
      by simp only [arc,Nat.fold_succ]
    simp only [step,hp,hs]
    refine ⟨by rw [show 2*(k+1)+1=2*k+1+1+1 by omega,pow_succ _ (2*k+1+1),pow_succ _ (2*k+1)],
      by rw [pow_succ,mul_neg_one],?_⟩
    have t : |(-1:ℝ)^k*(↑(D/(b^(2*k+1)*(2*k+1))):ℝ)/D - summand b k| ≤ 1/D := by
      have h := floorBound D (b^(2*k+1)*(2*k+1)) hd (by positivity)
      rw [summand,mul_div_assoc,mul_div_assoc,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      rw [one_div_pow,div_div]
      simpa only [Nat.cast_mul,Nat.cast_pow,one_mul] using h
    rw [sum_range_succ,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
      Int.cast_neg,Int.cast_one,add_div,add_sub_add_comm,Nat.cast_succ,add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add he t)

theorem arcError (k b : ℕ) (hb : 2 ≤ b) :
    |((arc b (2^(2*k)) k).acc:ℝ)/2^(2*k) - Real.arctan (1/(b:ℝ))| ≤
      ((k:ℝ)+2)/2^(2*k) := by
  have h := (arcInvariant b (2^(2*k)) k hb (by positivity)).2.2
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  have z := tail k b hb
  rw [abs_sub_comm] at z
  exact (abs_sub_le _ _ _).trans ((add_le_add h z).trans_eq (by ring))

theorem piError (k : ℕ) :
    |(piNum k:ℝ)/2^(2*k) - Real.pi| ≤ 16/(2:ℝ)^k := by
  have h := Real.arctan_add (x:=(1:ℝ)/2) (y:=1/3) (by norm_num)
  rw [show ((1:ℝ)/2 + 1/3)/(1-1/2*(1/3))=1 by norm_num,Real.arctan_one] at h
  have a := abs_le.mp (arcError k 2 (by decide))
  have b := abs_le.mp (arcError k 3 (by decide))
  norm_num only [Nat.cast_ofNat] at a b
  have u : (k:ℝ)+2 ≤ 2*(2:ℝ)^k := by
    have h1 : (k:ℝ) < 2^k := by exact_mod_cast Nat.lt_two_pow_self (n:=k)
    have h2 : (k:ℝ)+1 ≤ 2^k := by exact_mod_cast Nat.lt_two_pow_self (n:=k)
    linarith [one_le_pow₀ (n:=k) (by norm_num : (1:ℝ) ≤ 2)]
  have he : 8*((k:ℝ)+2)/2^(2*k) ≤ 16/(2:ℝ)^k := by
    rw [two_mul k,pow_add]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right u (show (0:ℝ) ≤ 2^k by positivity)]
  rw [piNum,Int.cast_mul,Int.cast_ofNat,Int.cast_add,abs_le]
  rw [mul_div_assoc,add_div]
  rw [mul_div_assoc] at he
  constructor <;> linarith only [a.1,a.2,b.1,b.2,h,he]

end
end Rectangles.Analysis.Seeds
