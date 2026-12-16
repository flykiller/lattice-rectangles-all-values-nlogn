import FastCalcNat

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g h : α → ℤ} {n m : α → ℕ}

/-- A complex integer is stored as two signed words. -/
structure V (E : α → ι → ℤ) (u : α → VecZ) : Prop where
  re : Z E (fun x ↦ (u x).1)
  im : Z E (fun x ↦ (u x).2)

namespace V
variable {u v : α → VecZ}

theorem const (r : VecZ) : V E (fun _ ↦ r) := ⟨Z.const r.1,Z.const r.2⟩

theorem eq (a : V E u) (h : ∀ x, u x = v x) : V E v := (funext h) ▸ a

theorem add (a : V E u) (b : V E v) : V E (fun x ↦ u x + v x) :=
  ⟨a.re.add b.re,a.im.add b.im⟩

theorem neg (a : V E u) : V E (fun x ↦ (-(u x).1,-(u x).2)) := ⟨a.re.neg,a.im.neg⟩

theorem mul (a : V E u) (b : V E v) : V E (fun x ↦ times (u x) (v x)) :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im),(a.re.mul b.im).add (a.im.mul b.re)⟩

theorem select {p : α → Prop} [∀ x, Decidable (p x)]
    (hp : Z E (fun x ↦ if p x then 1 else 0)) (a : V E u) (b : V E v) :
    V E (fun x ↦ if p x then u x else v x) :=
  ⟨(Z.select hp a.re b.re).eq (fun x ↦ by by_cases h : p x <;> simp [h]),
    (Z.select hp a.im b.im).eq (fun x ↦ by by_cases h : p x <;> simp [h])⟩

theorem sum {k : ℕ} {u : α → Fin k → VecZ} (a : ∀ i, V E (fun x ↦ u x i)) :
    V E (fun x ↦ (List.ofFn (u x)).sum) := by
  induction k with
  | zero => exact (const 0).eq (by simp)
  | succ k ih =>
    have b := ih (u := fun x i ↦ u x i.succ) (fun i ↦ a i.succ)
    exact ((a 0).add b).eq (fun x ↦ by simp [List.ofFn_succ])

theorem bound (a : V E u) : Num E (fun x ↦ (Series.vector (u x)).bound) :=
  a.re.natAbs.add a.im.natAbs

theorem mass {k : ℕ} {u : α → Fin k → VecZ} (a : ∀ i, V E (fun x ↦ u x i)) :
    Num E (fun x ↦ Interp.mass k (u x)) :=
  Num.sum (u := fun x i ↦ (Series.vector (u x i)).bound) (fun i ↦ (a i).bound)

theorem dot {k : ℕ} {u v : α → Fin k → VecZ} (a : ∀ i, V E (fun x ↦ u x i))
    (b : ∀ i, V E (fun x ↦ v x i)) :
    V E (fun x ↦ Interp.dot k (u x) (v x)) :=
  sum (u := fun x i ↦ times (u x i) (v x i)) (fun i ↦ (a i).mul (b i))

end V

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
