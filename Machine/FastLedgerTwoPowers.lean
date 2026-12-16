import FastLedgerOddPowers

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

namespace Powers
open Factors Trial
variable {b : α → ℕ} {a' : α → ℕ}

open BinaryAxis

theorem boolSign (q : ℕ) (h : 1 < q) (u : Fin 2) :
    (if u.val=0 then 1 else q-1) =
    val (if finTwoEquiv u then (-1 : Poles.U q) else 1) := by
  fin_cases u
  · exact (Trial.valOne (k:=q) (by omega)).symm
  · cases q with
    | zero => omega
    | succ q => exact (ZMod.val_neg_one q).symm

theorem binaryEq (k : ℕ) (i : Ix (binary k).shape) :
    binaryAt (2^(k+1)) i.val = val ((binary k).code.symm i) := by
  match k with
  | 0 =>
    have h : ∀ i : Fin 1, binaryAt (2^1) i.val = val ((binary 0).code.symm i) := by decide
    exact h i
  | 1 =>
    have h : ∀ i : Fin 2, binaryAt (2^2) i.val = val ((binary 1).code.symm i) := by decide
    exact h i
  | k+2 =>
    have hq : 1 < modulus k := one_lt_pow₀ (by decide) (by omega)
    have he : modulus k/4=len k := by
      rw [modulus,show k+3=k+1+2 by omega,pow_add,show 2^2=(4:ℕ) by decide,Nat.mul_div_cancel _ (by decide)]
    change binaryAt (modulus k) i.val = val ((if finTwoEquiv (Fin.divNat i)
        then (-1 : Poles.U (modulus k)) else 1) * five k ^ (Fin.modNat i).val)
    unfold binaryAt signAt Poles.val
    rw [he,Units.val_mul,ZMod.val_mul]
    have hw := boolSign _ hq (Fin.divNat i)
    unfold Poles.val at hw
    rw [← hw]
    simp only [BinaryAxis.five,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,← Nat.cast_pow,ZMod.val_natCast]
    rfl

end Powers
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
