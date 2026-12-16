import FastCalcScalar

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g h : α → ℤ} {n m : α → ℕ}

namespace Z

theorem equal (a : Z E f) (b : Z E g) : Z E (fun x ↦ if f x = g x then 1 else 0) := by
  refine (((const 1).sub (a.lt b)).sub (b.lt a)).eq ?_
  intro x
  split_ifs <;> omega

/-- All denominators presented to the division instruction are positive,
    including on a branch where the mathematical quotient is defined as zero. -/
theorem div (a : Z E f) (b : Z E g) : Z E (fun x ↦ f x / g x) := by
  have z : Z E (fun _ ↦ 0) := const 0
  have e := b.equal z
  have u := a.quot (b.abs.add e) (fun x ↦ by
    by_cases h : g x = 0
    · simp [h]
    · simp [h])
  refine (select e z (select (b.lt z) u.neg u)).eq ?_
  intro x
  by_cases h : g x = 0
  · simp [h]
  by_cases l : g x < 0
  · simp [h,l,abs_of_neg l,Int.ediv_neg]
  · simp [h,l,abs_of_nonneg (le_of_not_gt l)]

theorem mod (a : Z E f) (b : Z E g) : Z E (fun x ↦ f x % g x) :=
  (a.sub (b.mul (a.div b))).eq (fun _ ↦ (Int.emod_def ..).symm)

theorem round (a : Z E f) (b : Z E g) :
    Z E (fun x ↦ Fixed.nearest (f x) (g x)) := by
  exact (((const 2).mul a).add b).div ((const 2).mul b)

end Z

namespace Num

theorem val (a : Num E n) : Z E (fun x ↦ (n x:ℤ)) := a

theorem const (k : ℕ) : Num E (fun _ ↦ k) := Z.nat k

theorem eq (a : Num E n) (h : ∀ x, n x = m x) : Num E m := (funext h) ▸ a

theorem add (a : Num E n) (b : Num E m) : Num E (fun x ↦ n x + m x) :=
  (a.val.add b.val).eq (by simp)

theorem sub (a : Num E n) (b : Num E m) : Num E (fun x ↦ n x - m x) :=
  (a.val.sub b.val).toNat.eq (fun x ↦ by omega)

theorem mul (a : Num E n) (b : Num E m) : Num E (fun x ↦ n x * m x) :=
  (a.val.mul b.val).eq (by simp)

theorem div (a : Num E n) (b : Num E m) : Num E (fun x ↦ n x / m x) :=
  (a.val.div b.val).eq (fun _ ↦ (Int.natCast_ediv ..).symm)

theorem mod (a : Num E n) (b : Num E m) : Num E (fun x ↦ n x % m x) :=
  (a.val.mod b.val).eq (fun _ ↦ (Int.natCast_emod ..).symm)

theorem pow (a : Num E n) (k : ℕ) : Num E (fun x ↦ n x ^ k) :=
  (a.val.pow k).eq (by simp)

theorem select {p : α → Prop} [∀ x, Decidable (p x)]
    (hp : Z E (fun x ↦ if p x then 1 else 0)) (a : Num E n) (b : Num E m) :
    Num E (fun x ↦ if p x then n x else m x) :=
  (Z.select hp a.val b.val).eq (fun x ↦ by by_cases h : p x <;> simp [h])

theorem sum {k : ℕ} {u : α → Fin k → ℕ} (a : ∀ i, Num E (fun x ↦ u x i)) :
    Num E (fun x ↦ (List.ofFn (u x)).sum) := by
  induction k with
  | zero => exact (const 0).eq (by simp)
  | succ k ih =>
    have b := ih (u := fun x i ↦ u x i.succ) (fun i ↦ a i.succ)
    exact ((a 0).add b).eq (fun x ↦ by simp [List.ofFn_succ])

end Num

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
