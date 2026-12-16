import FastLedgerTrial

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

def first (p : ℕ) : List ℕ → ℕ
  | [] => 1
  | u :: us => if score p u (arity (p-1)) = 1 then u else first p us

theorem agree (hp : k.Prime) (l : List (Poles.U k)) :
    val (OddAxis.scan (CRT.bases (k-1)) l).1 = first k (l.map Poles.val) := by
  induction l with
  | nil => exact valOne hp.one_lt
  | cons u us ih =>
    rw [OddAxis.scan,List.map_cons,first]
    by_cases h : OddAxis.passes (CRT.bases (k-1)) u = true
    · rw [ite_eq_left h,ite_eq_left ((passes hp u).mp h)]
    · rw [ite_eq_right h,ite_eq_right (mt (passes hp u).mpr h)]
      exact ih

theorem ordered (hp : k.Prime) : (unitList k).map Poles.val = List.range' 1 (k-1) := by
  have he : (unitList k).map Poles.val = residues k := by
    rw [unitList,List.map_map]
    have hu : Poles.val ∘ asUnit k = fun i ↦ id i.val := funext (unitValue k)
    rw [hu,List.attach_map_val,List.map_id_fun];rfl
  rw [he,residues,List.range_eq_range']
  have hp' := hp.one_lt
  have hr : List.range' 0 k = 0 :: List.range' 1 (k-1) := by
    conv => lhs;rw [show k=k-1+1 by omega,List.range'_succ]
  rw [hr,List.filter_cons_of_neg (by simp [hp.ne_one])]
  apply List.filter_eq_self.mpr
  intro a ha
  obtain ⟨i,hi,h⟩ := List.mem_range'.mp ha
  rw [Nat.one_mul] at h
  apply decide_eq_true
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm

def best (p i : ℕ) := first p (List.range' (p-i) i)

theorem initial (p : ℕ) : best p 0 = 1 := rfl

theorem advance (hi : i < k-1) :
    best k (i+1) = if score k (k-(i+1)) (arity (k-1)) = 1 then k-(i+1) else best k i := by
  rw [best,List.range'_succ,first,show k-(i+1)+1=k-i by omega]
  rfl

theorem selected (hp : k.Prime) : best k (k-1) = val (OddAxis.search k).1 := by
  have := hp.one_lt
  rw [OddAxis.search,agree hp,ordered hp,best,show k-(k-1)=1 by omega]

theorem bounded (hp : k.Prime) (hi : i ≤ k-1) : best k i < k := by
  induction i with
  | zero => exact hp.one_lt
  | succ i ih =>
    rw [advance hi]
    have := ih (by omega)
    split <;> omega
end Trial
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
