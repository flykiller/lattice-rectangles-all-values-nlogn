import FastCellExtra

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace Cells.Calc
open Line Line.Fixed

variable {α ι : Type} {E : α → ι → ℤ}
variable {f g h : α → ℤ} {n m : α → ℕ}

/-- A fixed formula for a family of integers, with every divisor certified
    at each input. A family may encode all size assumptions in its domain. -/
def Z (E : α → ι → ℤ) (f : α → ℤ) : Prop :=
  ∃ e : Formula ι, ∀ x, e.valid (E x) ∧ e.eval (E x) = f x

def Num (E : α → ι → ℤ) (n : α → ℕ) := Z E (fun x ↦ (n x:ℤ))

namespace Z

theorem input (i : ι) : Z E (fun x ↦ E x i) :=
  ⟨.input i,fun _ ↦ ⟨True.intro,rfl⟩⟩

theorem nat (k : ℕ) : Z E (fun _ ↦ (k:ℤ)) :=
  ⟨.nat k,fun _ ↦ ⟨True.intro,rfl⟩⟩

theorem eq (a : Z E f) (h : ∀ x, f x = g x) : Z E g := (funext h) ▸ a

theorem add (a : Z E f) (b : Z E g) : Z E (fun x ↦ f x + g x) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨u+v,fun x ↦ ⟨(Formula.validPlus ..).mpr ⟨(hu x).1,(hv x).1⟩,
    congrArg₂ (·+·) (hu x).2 (hv x).2⟩⟩

theorem sub (a : Z E f) (b : Z E g) : Z E (fun x ↦ f x - g x) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨u-v,fun x ↦ ⟨(Formula.validMinus ..).mpr ⟨(hu x).1,(hv x).1⟩,
    congrArg₂ (·-·) (hu x).2 (hv x).2⟩⟩

theorem mul (a : Z E f) (b : Z E g) : Z E (fun x ↦ f x * g x) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨u*v,fun x ↦ ⟨(Formula.validTimes ..).mpr ⟨(hu x).1,(hv x).1⟩,
    congrArg₂ (·*·) (hu x).2 (hv x).2⟩⟩

theorem neg (a : Z E f) : Z E (fun x ↦ -f x) :=
  ((nat 0).sub a).eq (by simp)

theorem const (z : ℤ) : Z E (fun _ ↦ z) :=
  ((nat z.toNat).sub (nat (-z).toNat)).eq (fun _ ↦ by omega)

theorem pow (a : Z E f) (k : ℕ) : Z E (fun x ↦ f x ^ k) := by
  induction k with
  | zero => exact (const 1).eq (by simp)
  | succ k ih => exact (ih.mul a).eq (fun _ ↦ (pow_succ ..).symm)

theorem quot (a : Z E f) (b : Z E g) (hp : ∀ x, 0 < g x) :
    Z E (fun x ↦ f x / g x) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨Formula.quot u v,fun x ↦ ⟨?_,?_⟩⟩
  · rw [Formula.validQuot,(hv x).2]
    exact ⟨(hu x).1,(hv x).1,hp x⟩
  · rw [Formula.evalQuot,(hu x).2,(hv x).2]

theorem nearest (a : Z E f) (b : Z E g) (hp : ∀ x, 0 < g x) :
    Z E (fun x ↦ Fixed.nearest (f x) (g x)) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨Formula.round u v,fun x ↦ ⟨?_,?_⟩⟩
  · rw [Formula.validRound,(hv x).2]
    exact ⟨(hu x).1,(hv x).1,hp x⟩
  · rw [Formula.evalRound,(hu x).2,(hv x).2]

theorem lt (a : Z E f) (b : Z E g) : Z E (fun x ↦ if f x < g x then 1 else 0) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨Formula.less u v,fun x ↦ ⟨?_,?_⟩⟩
  · exact (Formula.validLess ..).mpr ⟨(hu x).1,(hv x).1⟩
  · rw [Formula.evalLess,(hu x).2,(hv x).2]

theorem select {p : α → Prop} [∀ x, Decidable (p x)]
    (hp : Z E (fun x ↦ if p x then 1 else 0)) (a : Z E f) (b : Z E g) :
    Z E (fun x ↦ if p x then f x else g x) := by
  refine (b.add (hp.mul (a.sub b))).eq ?_
  intro x
  by_cases hx : p x <;> simp [hx]

theorem toNat (a : Z E f) : Num E (fun x ↦ (f x).toNat) := by
  obtain ⟨u,hu⟩ := a
  refine ⟨Formula.clamp u,fun x ↦ ⟨(Formula.validClamp ..).mpr (hu x).1,?_⟩⟩
  rw [Formula.evalClamp,(hu x).2]

theorem abs (a : Z E f) : Z E (fun x ↦ |f x|) := by
  obtain ⟨u,hu⟩ := a
  refine ⟨Formula.magnitude u,fun x ↦ ⟨(Formula.validMagnitude ..).mpr (hu x).1,?_⟩⟩
  rw [Formula.evalMagnitude,(hu x).2]

theorem natAbs (a : Z E f) : Num E (fun x ↦ (f x).natAbs) := a.abs.eq (by simp)

end Z
end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
