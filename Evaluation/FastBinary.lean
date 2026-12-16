import FastLayout
import Mathlib.Data.Nat.Totient
namespace Rectangles.Analysis.Digits.Fast.Machine.BinaryAxis
open Poles Blue Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

-- res:transform, main.tex 1935-1938. Work with the exact natural powers
-- only in the proof. Runtime uses the residue 5 and modular arithmetic.
abbrev modulus (k : ℕ) := 2^(k+3)
abbrev len (k : ℕ) := 2^(k+1)
def five (k : ℕ) : U (modulus k) :=
  ZMod.unitOfCoprime 5 ((show Nat.Coprime 5 2 by decide).pow_right _)

theorem oddFactor (k : ℕ) : ∃ t : ℕ, 5^(2^k) = 1+2^(k+2)*(2*t+1) := by
  induction k with
  | zero => exact ⟨0,by decide⟩
  | succ k ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨t+2^k*(2*t+1)^2,?_⟩
    rw [pow_succ 2 k,pow_mul,h]
    ring

theorem fivePow (k j : ℕ) :
    (five k)^j = 1 ↔ (5:ℕ)^j ≡ 1 [MOD modulus k] := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  rw [Units.ext_iff,Units.val_pow_eq_pow_val,Units.val_one]
  simp only [five,ZMod.coe_unitOfCoprime,Nat.cast_ofNat]

theorem fiveOrder (k : ℕ) : orderOf (five k) = len k := by
  apply orderOf_eq_prime_pow
  · rw [fivePow,Nat.ModEq.comm,Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (by positivity) : 1 ≤ (5:ℕ)^(2^k))]
    obtain ⟨t,h⟩ := oddFactor k
    rw [h,Nat.add_sub_cancel_left,modulus,show k+3=k+2+1 by rfl,pow_succ,
      Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^(k+2))]
    omega
  · rw [fivePow,Nat.ModEq.comm,Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (by positivity) : 1 ≤ (5:ℕ)^(2^(k+1)))]
    obtain ⟨t,h⟩ := oddFactor (k+1)
    rw [h,Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _

def modFour (k : ℕ) : ZMod (modulus k) →+* ZMod 4 :=
  ZMod.castHom (show 4 ∣ modulus k from pow_dvd_pow 2 (by omega : 2 ≤ k+3)) _

theorem detects (k : ℕ) (r : Bool) (i : ℕ) :
    modFour k (coord (-1) (five k) r i : ZMod (modulus k)) =
      (if r then -1 else 1) := by
  have hf : modFour k (five k : ZMod (modulus k)) = 1 := by
    rw [five,ZMod.coe_unitOfCoprime,map_natCast]
    decide
  cases r <;> simp [coord,Units.val_pow_eq_pow_val,hf]

theorem unique (k : ℕ) :
    Set.InjOn (fun p : Bool × ℕ => coord (-1) (five k) p.1 p.2) (↑(domain (len k))) := by
  rintro ⟨r,i⟩ hi ⟨s,j⟩ hj hij
  have h := congrArg (fun u : U (modulus k) => modFour k (u : ZMod (modulus k))) hij
  dsimp only at h hij
  rw [detects,detects] at h
  have hrs : r = s := by
    cases r <;> cases s <;> first | rfl | exact absurd h (by decide)
  subst s
  have hx : (five k)^i = (five k)^j := mul_left_cancel hij
  have hl : i < orderOf (five k) := by
    rw [fiveOrder]; exact mem_range.mp (mem_product.mp hi).2
  have hr : j < orderOf (five k) := by
    rw [fiveOrder]; exact mem_range.mp (mem_product.mp hj).2
  have he : i = j := pow_injOn_Iio_orderOf (x:=five k) hl hr hx
  rw [he]

theorem chart (k : ℕ) : PairChart (modulus k) (len k) (-1) (five k) := by
  refine ⟨(fiveOrder k) ▸ pow_orderOf_eq_one (five k), by simp,unique k,?_⟩
  let f := fun p : Bool × ℕ => coord (-1) (five k) p.1 p.2
  have hall : (domain (len k)).image f = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_iff.mpr (unique k),card_univ,ZMod.card_units_eq_totient,
      domain,card_product,card_univ,Fintype.card_bool,card_range]
    rw [modulus,Nat.totient_prime_pow_succ Nat.prime_two (k+2),len]
    simp [pow_succ,mul_comm]
  intro u _
  exact mem_image.mp (hall.symm ▸ (mem_univ u) : u ∈ (domain (len k)).image f)

end Rectangles.Analysis.Digits.Fast.Machine.BinaryAxis
