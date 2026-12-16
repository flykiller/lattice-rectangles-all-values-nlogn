import FastLedgerLeastTable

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
namespace Factors

def multiplicity (l : ℕ) := l.factorization (least l)
def primary (l : ℕ) := least l ^ multiplicity l
def rest (l : ℕ) := l / primary l

theorem leastPrime (l : ℕ) : (least l).Prime := by
  by_cases h : l=1
  · rw [h,least,Nat.minFac_one]
    exact Nat.prime_two
  have hp := Nat.minFac_prime h
  rwa [least,max_eq_right hp.two_le]

theorem selected (h : 1 < k) : least k = k.minFac :=
  max_eq_right (Nat.minFac_prime (by omega)).two_le

theorem primaryPos (l : ℕ) : 0 < primary l := pow_pos (leastPrime l).pos _

theorem primaryDiv (l : ℕ) : primary l ∣ l := Nat.ordProj_dvd _ _

theorem restored (l : ℕ) : primary l * rest l = l := Nat.ordProj_mul_ordCompl_eq_self .. 

theorem primaryBound (l : ℕ) : primary l ≤ l+1 := by
  by_cases hl : l = 0
  · simp [hl,primary,multiplicity]
  exact (Nat.le_of_dvd (by omega : 0 < l) (primaryDiv l)).trans (Nat.le_succ l)

theorem powerBound (hi : i ≤ multiplicity k) : least k^i ≤ k+1 :=
  (Nat.pow_le_pow_right (leastPrime k).pos hi).trans (primaryBound _)

theorem countBound (k : ℕ) : multiplicity k ≤ k := by
  have h₁ := Nat.lt_two_pow_self (n:=multiplicity k)
  have h₂ := (Nat.pow_le_pow_left (leastPrime k).two_le (multiplicity k)).trans (powerBound le_rfl)
  omega

theorem again (k i : ℕ) :
    i < multiplicity k ↔ 0 < k ∧ k%(least k^i*least k) = 0 := by
  by_cases h : k=0
  · simp [h,multiplicity]
  rw [← pow_succ,← Nat.dvd_iff_mod_eq_zero,(leastPrime _).pow_dvd_iff_le_factorization h,
    and_iff_right (by omega : 0 < k)]
  rfl

theorem powerLoop (hn : Num W.env n) (hp : Num W.env (fun x ↦ least (n x))) :
    OneLoop.Machine W (fun x ↦ multiplicity (n x))
      (fun x i ↦ ((least (n x)^i:ℕ):ℤ)) := by
  refine ⟨(Z.const 1).eq (by simp),?_,?_,?_⟩
  · obtain ⟨d,hd⟩ := (World.realize (hn.add (Num.const 1)).val).narrow
    exact ⟨d,fun x hx i hi ↦ smallNatLe (hd _ hx) (powerBound hi)⟩
  · intro β U q i v hl hv
    have hu := v.number hn
    have hs : Num U.env (fun y ↦ least (n (q y))^i y) := hv
    have ht := Codec.testLt (Num.const 0) hu
    have he := (hu.mod (hs.mul (v.number hp))).val.equal (Z.const 0)
    refine (ht.mul he).eq ?_
    intro y
    have hm := again (n (q y)) (i y)
    simp only [Int.natCast_eq_zero]
    split_ifs <;> first | rfl | tauto
  · intro β U q i v hl hv
    exact (hv.mul (v.number hp).val).eq (fun y ↦ by rw [pow_succ, Nat.cast_mul])

end Factors
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
