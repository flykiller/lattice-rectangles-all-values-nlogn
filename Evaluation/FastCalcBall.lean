import FastCalcFraction

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g h : α → ℤ} {n m : α → ℕ}

/-- Arithmetic on rational complex values carries the error majorant in
    a fourth word. The rules below construct both outputs. -/
structure B (E : α → ι → ℤ) (u : α → Interp.Ball) : Prop where
  out : F E (fun x ↦ (u x).out)
  cap : Num E (fun x ↦ (u x).cap)

namespace B
variable {u v : α → Interp.Ball}

theorem const (r : Interp.Ball) : B E (fun _ ↦ r) :=
  ⟨F.const r.out,Num.const r.cap⟩

theorem eq (a : B E u) (h : ∀ x, u x = v x) : B E v := (funext h) ▸ a

theorem select {p : α → Prop} [∀ x, Decidable (p x)]
    (hp : Z E (fun x ↦ if p x then 1 else 0)) (a : B E u) (b : B E v) :
    B E (fun x ↦ if p x then u x else v x) :=
  ⟨(F.select hp a.out b.out).eq (fun x ↦ by by_cases h : p x <;> simp [h]),
    (Num.select hp a.cap b.cap).eq (fun x ↦ by by_cases h : p x <;> simp [h])⟩

theorem plus (a : B E u) (b : B E v) : B E (fun x ↦ (u x).plus (v x)) :=
  ⟨a.out.plus b.out,a.cap.add b.cap⟩

theorem product (a : B E u) (b : B E v) : B E (fun x ↦ (u x).product (v x)) :=
  ⟨a.out.product b.out,((Num.const 3).mul a.cap).mul b.cap⟩

theorem neg (a : B E u) : B E (fun x ↦ (u x).neg) := ⟨a.out.opposite,a.cap⟩

theorem rational (a : Num E n) (b : Num E m) :
    B E (fun x ↦ Interp.rational (n x) (m x)) :=
  ⟨⟨a.val,Z.const 0,b.val⟩,a⟩

theorem nat (a : Num E n) : B E (fun x ↦ Regular.natZ (n x)) :=
  rational a (Num.const 1)

theorem exactZ {z : α → VecZ} (a : V E z) (b : Z E (fun x ↦ 2^n x)) :
    B E (fun x ↦ Interp.exactZ (n x) (z x)) :=
  ⟨F.ratio a b (Num.const 1),a.bound⟩

theorem vec {z : α → VecZ} (a : V E z) : B E (fun x ↦ Fields.vec (z x)) :=
  exactZ (n := fun _ ↦ 0) a (Z.const (2^0))

theorem signed (a : Z E f) : B E (fun x ↦ Fields.signed (f x)) :=
  vec (z := fun x ↦ (f x,0)) ⟨a,Z.const 0⟩

theorem recip {z : α → VecZ} (a : V E z) :
    B E (fun x ↦ Interp.recipZ (z x)) :=
  ⟨F.ratioZ (V.const (1,0)) a,Num.const 1⟩

theorem power (a : B E u) (k : ℕ) : B E (fun x ↦ Regular.powerZ (u x) k) := by
  induction k with
  | zero => exact const (Regular.natZ 1)
  | succ k ih => exact ih.product a

theorem sum {v : α → ℕ → Interp.Ball} {k : ℕ} (a : ∀ i < k, B E (fun x ↦ v x i)) :
    B E (fun x ↦ Regular.sumZ (v x) k) := by
  induction k with
  | zero => exact const (Regular.natZ 0)
  | succ k ih =>
    exact (ih (fun i hi ↦ a i (by omega))).plus (a k (by omega))

end B

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
