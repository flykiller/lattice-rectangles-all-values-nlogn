import FastLedgerPath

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

theorem arityLe (h : k < l) : arity k ≤ Nat.clog 2 l :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((bound k).trans (Nat.le_trans h (Nat.le_pow_clog (by decide : 1 < 2) l)))

theorem factorAt (hi : i < arity k) :
    (CRT.bases k)[i]? = some (least (after k i)) := by
  rw [← List.head?_drop,← suffix,bases ((active k i).mp hi)]
  rfl

theorem factor (j : Fin (arity k)) :
    (CRT.bases k)[j.val]'j.isLt = least (after k j.val) :=
  Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans (factorAt j.isLt))

theorem untouched (h : 0 < k) (hm : p' ∈ CRT.bases (rest k)) :
    (rest k).factorization p' = k.factorization p' := by
  have hn : least k ≠ p' := by
    rintro rfl
    exact (leastPrime _).coprime_iff_not_dvd.mp (splits h)
      (Nat.mem_primeFactors.mp (CRT.memBase.mp hm)).2.1
  have he := Nat.factorization_mul (primaryPos k).ne' (restPos h).ne'
  rw [restored] at he
  rw [he,Finsupp.add_apply,primary,(leastPrime _).factorization_pow,
    Finsupp.single_eq_of_ne (Ne.symm hn),zero_add]

theorem samePower (h : 0 < k) (hm : p' ∈ CRT.bases (after k i)) :
    (after k i).factorization p' = k.factorization p' := by
  induction i with
  | zero => rfl
  | succ i ih =>
    refine (untouched (afterPos h i) hm).trans (ih ?_)
    exact CRT.memBase.mpr (Nat.mem_primeFactors.mpr
      ⟨(CRT.primePower hm).1,
        (Nat.mem_primeFactors.mp (CRT.memBase.mp hm)).2.1.trans (restDiv _),
        (afterPos h i).ne'⟩)

theorem powerAt (hi : i < arity k) :
    primary (after k i) = CRT.power k (least (after k i)) := by
  have hp := (active k i).mp hi
  have hk := afterLe k i
  rw [primary,multiplicity,samePower (by omega : 0 < k) (leastIn hp)]

end Factors
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
