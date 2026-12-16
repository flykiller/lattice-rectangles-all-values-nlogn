import FastLedgerCosts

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
namespace Trial
open Factors
variable {b : α → ℕ} {a' : α → ℕ}

theorem valPow (hp : 0 < k) (u : Poles.U k) (i : ℕ) :
    val (u^i) = val u ^ i % k := by
  let : NeZero k := ⟨hp.ne'⟩
  rw [← ZMod.val_natCast,Nat.cast_pow]
  change ((u : ZMod k)^i).val = (((((u:ZMod k).val):ZMod k))^i).val
  rw [ZMod.natCast_zmod_val]

theorem valOne (hp : 1 < k) : val (1 : Poles.U k) = 1 := by
  let : Fact (1 < k) := ⟨hp⟩
  exact ZMod.val_one _

def check (p a j : ℕ) := if a^((p-1)/(CRT.bases (p-1)).getD j 1)%p = 1 then 0 else 1

def score (p a : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => score p a j * check p a j

theorem small (p a j : ℕ) : score p a j ≤ 1 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [score,check]
    split <;> simp only [mul_zero,mul_one] <;> omega

theorem all (p a j : ℕ) : score p a j = 1 ↔ ∀ i < j, check p a i = 1 := by
  induction j with
  | zero => simp [score]
  | succ j ih =>
    have hh (m n : ℕ) : m*n=1 ↔ m=1 ∧ n=1 :=
      ⟨fun h ↦ ⟨Nat.eq_one_of_mul_eq_one_right h,Nat.eq_one_of_mul_eq_one_left h⟩,
        by rintro ⟨rfl,rfl⟩;rfl⟩
    rw [score,hh,ih]
    constructor
    · rintro ⟨h,g⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact h _ hi
      · exact g
    · exact fun g ↦ ⟨fun i hi ↦ g _ (by omega),g j (by omega)⟩

theorem passes (hp : k.Prime) (u : Poles.U k) :
    OddAxis.passes (CRT.bases (k-1)) u = true ↔ score k (val u) (arity (k-1)) = 1 := by
  simp only [OddAxis.passes,List.all_map,List.all_eq_true,Function.comp_apply,id_eq,
    decide_eq_true_eq,all]
  have hm (i : ℕ) (hi : i < arity (k-1)) :
      check k (val u) i = 1 ↔ u^((k-1)/(CRT.bases (k-1))[i]'hi) ≠ 1 := by
    rw [check,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,
      ← valPow hp.pos,Ne,← (valInj hp.pos).eq_iff,valOne hp.one_lt]
    split <;> simp_all only [zero_ne_one,not_true_eq_false,not_false_eq_true]
  constructor
  · intro h i hi
    exact (hm i hi).mpr (h _ (List.getElem_mem hi))
  · intro h q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hq
    exact (hm i hi).mp (h i hi)

end Trial
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
