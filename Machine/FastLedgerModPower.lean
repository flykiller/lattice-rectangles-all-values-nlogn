import FastLedgerFactorRun

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}
namespace ModPower
open Panel.Ladder Cook.Power
variable {b : α → ℕ} {a' : α → ℕ}

def value (a k m i : ℕ) := a ^ prefixAt k i % m

theorem startValue (a k m : ℕ) : value a k m 0 = 1 % m := by
  have he := prefixBound (k:=k) (Nat.zero_le _)
  rw [pow_zero] at he
  rw [value,show prefixAt k 0 = 0 by omega,pow_zero]

theorem finish (a k m : ℕ) : value a k m (Panel.Ladder.bits k) = a^k % m := by
  simp only [value,prefixAt,Nat.sub_self,pow_zero,Nat.div_one]

theorem nextValue (a m : ℕ) (hi : i < Panel.Ladder.bits k) :
    value a k m (i+1) =
      (value a k m i * value a k m i % m *
        (if prefixAt k (i+1)%2 = 0 then 1 else a))%m := by
  let j := prefixAt k (i+1)
  have he : prefixAt k (i+1) = prefixAt k i*2+j%2 := by
    have := prefixEq hi
    unfold j
    omega
  have hu : a^(j%2) = if prefixAt k (i+1)%2 = 0 then 1 else a := by
    split
    · next h => rw [show j%2 = 0 from h,pow_zero]
    · next h => rw [show j%2 = 1 by unfold j;omega,pow_one]
  rw [value,he,pow_add,pow_mul,pow_two,hu,Nat.mod_mul_mod,value]
  rw [← Nat.mod_mul_mod (a^prefixAt k i * a^prefixAt k i),
    ← Nat.mod_mul_mod (a^prefixAt k i%m * (a^prefixAt k i%m))]
  rw [Nat.mul_mod (a^prefixAt k i) (a^prefixAt k i),← he]

def state (a k m i : ℕ) : Fin 6 → ℤ :=
  ![↑(Panel.Ladder.bits k-i:ℕ),↑k,↑(2^(Panel.Ladder.bits k-i):ℕ),↑a,↑m,↑(value a k m i)]

def states (a k m : α → ℕ) (x : α) := state (a x) (k x) (m x)

theorem upper (a k : ℕ) (hm : 0 < m) (i : ℕ) (j : Fin 6) :
    ∃ t : ℕ, state a k m i j = (t:ℤ) ∧ t ≤ Panel.Ladder.bits k+k+2^Panel.Ladder.bits k+a+m := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le (Panel.Ladder.bits k) i)
  have h₀ : 0 < 2^Panel.Ladder.bits k := by positivity
  have hv : value a k m i < m := Nat.mod_lt _ hm
  fin_cases j <;> refine ⟨_,rfl,?_⟩ <;> omega
end ModPower
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
