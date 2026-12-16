import FastPrepSortCompare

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

theorem tieEq (a b : Bool) (x y : ℕ) :
    (if a then if b then decide (x ≤ y) else true else false) =
      (a && (!b || decide (x ≤ y))) := by
  cases a <;> cases b <;> simp

theorem Params.before (h : Params E tasks) (slope flip : Bool)
    (i : Num E idx) (j : Num E best) :
    Flag E (fun x ↦ (tasks x).before slope flip (idx x) (best x)) := by
  have t := flagAnd (h.comparison slope flip i j)
    (flagOr (flagNeg (h.comparison slope flip j i)) (natLe i j))
  apply Z.eq t
  intro x
  simp only [Job.before,List.zipIdxLE,tieEq]

theorem Job.antisymm (a : J.before slope flip i j) (b : J.before slope flip j i) : i = j := by
  simp only [before,List.zipIdxLE,tieEq,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq] at a b
  obtain ⟨u,v⟩ := a
  obtain ⟨y,z⟩ := b
  simp [u,y] at v z
  exact le_antisymm v z

theorem Job.refl (J : Job) (slope flip : Bool) (i : ℕ) :
    J.before slope flip i i = true := by
  have h := J.total slope flip (J.atIndex slope i) (J.atIndex slope i)
  rw [Bool.or_self] at h
  simp [before,List.zipIdxLE,h]

end Sorting
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
