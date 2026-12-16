import FastPrepSortOrder

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Sorting
open Line.Build
variable {slope flip : Bool}

variable {ι : Type} {E : α → ι → ℤ} {tasks : α → Job} {J : Job} {x₀ y₀ : α → VecZ}
variable {c₁ c₂ : α → Bool} {idx best prev : α → ℕ}

namespace Job

def choose (J : Job) (slope flip : Bool) (p i k : ℕ) :=
  J.allowed slope flip p i && (decide (k = J.len slope) || J.before slope flip i k)

def sweep (J : Job) (slope flip : Bool) (p : ℕ) : ℕ → ℕ
  | 0 => J.len slope
  | j+1 =>
    let k := J.sweep slope flip p j
    if J.choose slope flip p j k then j else k

theorem legal {p : ℕ} (hj : j ≤ J.len slope) :
    J.sweep slope flip p j = J.len slope ∨
      (J.sweep slope flip p j < J.len slope ∧
        J.allowed slope flip p (J.sweep slope flip p j) = true) := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [sweep]
    split
    · rename_i h
      exact Or.inr ⟨hj,(Bool.and_eq_true _ _ |>.mp h).1⟩
    · exact ih (Nat.le_of_succ_le hj)

theorem wins (hi : i < J.len slope) (flip : Bool) (hj : j ≤ J.len slope)
    (ht : J.entry slope flip i < j) :
    J.sweep slope flip (J.prior slope flip i) j = J.entry slope flip i := by
  obtain ⟨ha,hb⟩ := min hi flip
  induction j with
  | zero => omega
  | succ j ih =>
    rw [sweep]
    have hu := Nat.le_of_succ_le hj
    rcases (Nat.le_of_lt_succ ht).eq_or_lt with he|he
    · subst j
      rw [ite_eq_left]
      simp only [choose,ha,Bool.true_and,Bool.or_eq_true,decide_eq_true_eq]
      rcases legal (p := J.prior slope flip i) (flip := flip) hu with h|⟨h,h'⟩
      · exact Or.inl h
      · exact Or.inr (hb _ h h')
    · rw [ih hu he]
      split
      · rename_i h
        simp only [choose,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
          (entryLt hi flip).ne,false_or] at h
        exact antisymm h.2 (hb j hj h.1)
      · rfl

theorem result (hi : i < J.len slope) (flip : Bool) :
    J.sweep slope flip (J.prior slope flip i) (J.len slope) = J.entry slope flip i :=
  wins hi flip le_rfl (entryLt hi flip)

end Job
end Sorting
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
