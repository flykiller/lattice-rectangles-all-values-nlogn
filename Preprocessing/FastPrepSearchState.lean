import FastPrepOneLoop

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


namespace Search
open Cells.Setup.Frame
variable {ι : Type} {E : α → ι → ℤ}
variable {t' : α → Array VecZ} {check : α → VecZ → Bool}
variable {d' a' b' i' j' : α → ℕ}
variable {test : VecZ → Bool} {D : Array VecZ} {a b d l : ℕ}

abbrev Bounds := ℕ × ℕ
def middle (s : Bounds) := (s.1+s.2)/2
def probe (s : Bounds) := if s.1 < s.2 then middle s else 0
def update (s : Bounds) (b : Bool) : Bounds :=
  if s.1 < s.2 then
    if b then (middle s+1,s.2) else (s.1,middle s)
  else s

def advance (test : VecZ → Bool) (D : Array VecZ) (s : Bounds) :=
  update s (test (D.getD (probe s) 0))

def walk (test : VecZ → Bool) (D : Array VecZ) (i : ℕ) :=
  (advance test D)^[i] (0,D.size)

def Valid (n : ℕ) (s : Bounds) := s.1 ≤ s.2 ∧ s.2 ≤ n

theorem done (test : VecZ → Bool) (D : Array VecZ) (l : ℕ) (s : Bounds)
    (h : ¬s.1 < s.2) : (advance test D)^[l] s = s :=
  Function.iterate_fixed (by simp only [advance,update,ite_eq_right h]) _

theorem correct (test : VecZ → Bool) (D : Array VecZ) (l : ℕ) (s : Bounds) :
    ((advance test D)^[l] s).1 = Box.search test D l s.1 s.2 := by
  induction l generalizing s with
  | zero => rfl
  | succ l ih =>
    rw [Box.search]
    by_cases h : s.1 < s.2
    · rw [Function.iterate_succ_apply,ih]
      simp only [advance,update,probe,middle,ite_eq_left h,show ((0,0):VecZ) = 0 by rfl]
      by_cases ht : test (D.getD ((s.1+s.2)/2) 0)
      · simp only [ite_eq_left ht]
      · simp only [ite_eq_right ht]
    · rw [done _ _ _ _ h,ite_eq_right h]

theorem valid (test : VecZ → Bool) (D : Array VecZ) (i : ℕ) : Valid D.size (walk test D i) := by
  induction i with
  | zero => exact ⟨Nat.zero_le _,le_rfl⟩
  | succ i ih =>
    rw [walk,Function.iterate_succ_apply']
    change Valid D.size (advance test D (walk test D i))
    unfold advance update
    split
    · split <;> simp only [Valid,middle] <;> unfold Valid at ih <;> omega
    · exact ih

theorem probeLt {n : ℕ} (s : Bounds) (h : Valid n s) (hn : 0 < n) : probe s < n := by
  unfold probe middle
  unfold Valid at h
  split <;> omega

end Search
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
