import FastPrimeSearch
namespace Rectangles.Analysis.Digits.Fast.Machine.OddAxis
open Poles Blue Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {p : ℕ}

-- Split the lift into coprime orders p-1 and p^k. No scan modulo p^(k+1).
def principal (p k : ℕ) : U (p^(k+1)) :=
  ZMod.unitOfCoprime (p+1) ((show Nat.Coprime (p+1) p by
    rw [add_comm,Nat.coprime_add_self_left]; simp).pow_right _)

def raised (k : ℕ) (u : U p) : U (p^(k+1)) :=
  (ZMod.unitOfCoprime (val u) ((valCoprime u).pow_right (k+1)))^(p^k)

def generator (p k : ℕ) : U (p^(k+1)) := raised k (search p).1 * principal p k

theorem principalTest (hp : p.Prime) (ho : Odd p) (j k : ℕ) :
    (principal p k)^(p^j) = 1 ↔ k ≤ j := by
  let : Fact p.Prime := ⟨hp⟩
  have hh : ¬ p ∣ p+1 := by
    rw [Nat.dvd_add_right (dvd_refl _)]
    exact hp.not_dvd_one
  have hpos : 1 < p+1 := Nat.succ_lt_succ hp.pos
  have hpow : 1 < (p+1)^(p^j) := one_lt_pow₀ hpos (pow_ne_zero _ hp.ne_zero)
  have he := Nat.multiplicity_pow_sub_pow ho hpos (by simp) hh (pow_ne_zero j hp.ne_zero)
  rw [one_pow,Nat.add_sub_cancel,← Nat.factorization_def _ hp,
    ← Nat.factorization_def _ hp,← Nat.factorization_def _ hp,hp.factorization_self,
    hp.factorization_pow,Finsupp.single_eq_same] at he
  have hcast : ((principal p k : U (p^(k+1))) : ZMod (p^(k+1))) =
      ((p+1 : ℕ) : ZMod (p^(k+1))) := ZMod.coe_unitOfCoprime _ _
  rw [Units.ext_iff,Units.val_pow_eq_pow_val,Units.val_one,hcast,← Nat.cast_pow,
    ← Nat.cast_one (R:=ZMod (p^(k+1))),ZMod.natCast_eq_natCast_iff,Nat.ModEq.comm,
    Nat.modEq_iff_dvd' hpow.le,hp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hpow),he]
  omega

theorem principalOrder (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    orderOf (principal p k) = p^k := by
  let : Fact p.Prime := ⟨hp⟩
  cases k with
  | zero =>
    have h := (principalTest hp ho 0 0).mpr le_rfl
    simp only [pow_zero,pow_one] at h
    rw [h,orderOf_one,pow_zero]
  | succ k =>
    exact orderOf_eq_prime_pow (fun h => (Nat.not_succ_le_self k)
      ((principalTest hp ho k (k+1)).mp h)) ((principalTest hp ho _ _).mpr le_rfl)

theorem disjoint (hp : p.Prime) (k : ℕ) : (p-1).Coprime (p^k) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  rw [hp.coprime_iff_not_dvd]
  have := hp.one_lt
  exact fun h => (not_le_of_gt (show p-1 < p by omega)) (Nat.le_of_dvd (by omega) h)

theorem raisedOrder (hp : p.Prime) (k : ℕ) (u : U p) (hu : orderOf u = p-1) :
    orderOf (raised k u) = p-1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let a := ZMod.unitOfCoprime (val u) ((valCoprime u).pow_right (k+1))
  let f := Units.map (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k))
    (ZMod p)).toMonoidHom
  have hf : f a = u := by
    apply Units.ext
    change ZMod.castHom _ (ZMod p) (a : ZMod (p^(k+1))) = (u : ZMod p)
    rw [show (a : ZMod (p^(k+1))) = (val u : ZMod (p^(k+1))) from
      ZMod.coe_unitOfCoprime _ _,map_natCast]
    exact ZMod.natCast_zmod_val _
  change orderOf (a^(p^k)) = p-1
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one,← pow_mul,← Nat.totient_prime_pow_succ hp k,
      ← ZMod.card_units_eq_totient]
    exact pow_card_eq_one
  · have h := orderOf_map_dvd f (a^(p^k))
    rw [map_pow,hf,Nat.Coprime.orderOf_pow (show (orderOf u).Coprime (p^k) by
      rw [hu]; exact disjoint hp k),hu] at h
    exact h

theorem generatorOrder (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    orderOf (generator p k) = (p^(k+1)).totient := by
  have ha := raisedOrder hp k _ (searchOrder hp)
  have hb := principalOrder hp ho k
  rw [generator,Commute.orderOf_mul_eq_mul_orderOf_of_coprime (Commute.all _ _),
    ha,hb,Nat.totient_prime_pow_succ hp k,mul_comm]
  rw [ha,hb]
  exact disjoint hp k

end Rectangles.Analysis.Digits.Fast.Machine.OddAxis
