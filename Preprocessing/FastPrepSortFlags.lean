import FastPrepSortPoints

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

theorem flagNeg (a : Flag E c₁) : Flag E (fun x ↦ !(c₁ x)) :=
  ((Z.const 1).sub a).eq (by intro x; cases h : c₁ x <;> simp [h])

theorem flagAnd (a : Flag E c₁) (b : Flag E c₂) : Flag E (fun x ↦ c₁ x && c₂ x) := by
  apply (Z.mul a b).eq
  intro x
  cases h : c₁ x <;> cases k : c₂ x <;> simp [h,k]

theorem flagOr (a : Flag E c₁) (b : Flag E c₂) : Flag E (fun x ↦ c₁ x || c₂ x) := by
  have t := flagNeg (flagAnd (flagNeg a) (flagNeg b))
  apply Z.eq t
  intro x
  cases h : c₁ x <;> cases k : c₂ x <;> simp [h,k]

theorem flagLe (a : Z E f) (b : Z E g) : Flag E (fun x ↦ decide (f x ≤ g x)) := by
  apply ((Z.const 1).sub (b.lt a)).eq
  intro x
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

theorem natLe (a : Num E n) (b : Num E p) : Flag E (fun x ↦ decide (n x ≤ p x)) := by
  exact Z.eq (flagLe a.val b.val) (by simp)

theorem natEq (a : Num E n) (b : Num E p) : Flag E (fun x ↦ decide (n x = p x)) := by
  exact (a.val.equal b.val).eq (by simp)

theorem slopeLe (a : V E x₀) (b : V E y₀) (h : ∀ x, 0 < (x₀ x).1)
    (k : ∀ x, 0 < (y₀ x).1) :
    Flag E (fun x ↦ Box.leSlope (y₀ x).1 (y₀ x).2 (x₀ x)) := by
  apply Z.eq (flagLe (a.im.mul b.re) (b.im.mul a.re))
  intro x
  simp only [Box.leSlope,Box.normPair,ite_eq_right (h x).ne',ite_eq_right (k x).ne',
    ite_eq_right (not_lt_of_ge (h x).le),ite_eq_right (not_lt_of_ge (k x).le)]

end Sorting
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
