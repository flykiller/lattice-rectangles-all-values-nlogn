import RoundDivision
import FastRamArithmetic

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N a s t k P c L : ℕ} {A D : ℤ}

open Division

-- In the reciprocal iteration the multiplications can be done modulo the
-- machine word. Only the value just before a shift needs a non-wrapping bound.
def reciprocalPair (s t : ℕ) (D : ℤ) (k : ℕ) :=
  Division.run D (seed (2^s) (2^t) D) k

theorem pairDenominator (s t k : ℕ) (D : ℤ) :
    (reciprocalPair s t D k).2 = 2^((s+t)*2^k) :=
  dyadicDenominator s t k D

theorem numeratorRange (hs : 0 < s) (hk : 0 < k)
    (hl : (2:ℤ)^t ≤ D) (hh : D < 2*2^t) :
    let p := reciprocalPair s t D k
    0 ≤ p.1 ∧ p.1 ≤ p.2 := by
  intro p
  let v := seed (2^s) (2^t) D
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hl
  have he : |residual D v| ≤ v.2 := by
    have hu : (2:ℤ) ≤ 2^s := le_self_pow₀ (by decide) hs.ne'
    exact (seedBound (by positivity : 0 < (2:ℤ)^s) (by positivity) hl hh).trans
      (mul_le_mul_of_nonneg_right hu (by positivity))
  have hr : 0 ≤ residual D p := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    unfold p reciprocalPair
    rw [Division.run,squareStep]
    exact sq_nonneg _
  have hx : residual D p ≤ p.2 := by
    change residual D (Division.run D v k) ≤ (Division.run D v k).2
    rw [(iteration D v k).1,(iteration D v k).2]
    exact (le_abs_self _).trans ((abs_pow ..).le.trans
      (pow_le_pow_left₀ (abs_nonneg _) he _))
  unfold Division.residual at hr hx
  have ha : 0 ≤ p.1 := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ D*p.1) hd
  exact ⟨ha,(le_mul_of_one_le_left ha (show 1 ≤ D by omega)).trans (by omega)⟩

def divisionFactor (c k : ℕ) := c + (c+1)*2^k

theorem roomForQuotient (ha : divisionFactor c k ≤ a) (hs : s ≤ P) (ht : t < c*P) :
    c*P+(s+t)*2^k ≤ a*P := by
  have h : s+t ≤ (c+1)*P := by rw [Nat.add_mul,one_mul]; omega
  calc
    _ ≤ c*P + ((c+1)*P)*2^k := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
    _ = divisionFactor c k * P := by unfold divisionFactor; ring
    _ ≤ a*P := Nat.mul_le_mul_right _ ha

theorem quotientBounds (hs : 0 < s) (hk : 0 < k)
    (hl : (2:ℤ)^t ≤ D) (hh : D < 2*2^t)
    (ha : 0 ≤ A) (hA : A < 2^L) (hw : L+(s+t)*2^k ≤ w) :
    let p := reciprocalPair s t D k
    let q := A*p.1 / p.2
    0 ≤ A*p.1 ∧ A*p.1 < 2^w ∧ 0 ≤ q ∧ 0 ≤ A-q*D ∧ A-q*D ≤ A := by
  intro p q
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hl
  have hp : p.2 = 2^((s+t)*2^k) := pairDenominator _ _ _ _
  have hu : 0 < p.2 := by rw [hp]; positivity
  obtain ⟨hn,hm⟩ := numeratorRange hs hk hl hh
  have hb : 0 ≤ A*p.1 := mul_nonneg ha hn
  have hq : 0 ≤ q := Int.ediv_nonneg hb hu.le
  refine ⟨hb,?_,hq,?_,sub_le_self _ (mul_nonneg hq hd.le)⟩
  · calc
      A*p.1 ≤ A*p.2 := mul_le_mul_of_nonneg_left hm ha
      _ < 2^L*p.2 := mul_lt_mul_of_pos_right hA hu
      _ = 2^(L+(s+t)*2^k) := by rw [hp,pow_add]
      _ ≤ 2^w := pow_le_pow_right₀ (by decide) hw
  · have he : q*p.2 ≤ A*p.1 := Int.ediv_mul_le _ hu.ne'
    have hD : D*p.1 ≤ p.2 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      apply sub_nonneg.mp
      change 0 ≤ residual D (Division.run D (seed _ _ _) (j+1))
      rw [Division.run,squareStep]
      exact sq_nonneg _
    apply sub_nonneg.mpr
    apply le_of_mul_le_mul_right _ hu
    calc
      q*D*p.2 = q*p.2*D := by ring
      _ ≤ A*p.1*D := mul_le_mul_of_nonneg_right he hd.le
      _ = A*(D*p.1) := by ring
      _ ≤ A*p.2 := mul_le_mul_of_nonneg_left hD ha

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
