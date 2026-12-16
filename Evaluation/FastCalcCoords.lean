import FastCalcRegular

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Series Parts
variable {N s b e : α → ℕ} {u : α → Fraction} {z : α → VecZ}

theorem F.integer (a : Z E f) : F E (fun x ↦ Parts.integer (f x)) :=
  ⟨a,Z.const 0,Z.const 1⟩

theorem F.dyadic (a : V E z) (hb : Z E (fun x ↦ 2^b x)) :
    F E (fun x ↦ Parts.dyadic (b x) (z x)) := F.ratio a hb (Num.const 1)

theorem F.power (a : F E u) (k : ℕ) : F E (fun x ↦ powerQ (u x) k) := by
  induction k with
  | zero => exact F.const (Parts.integer 1)
  | succ k ih => exact ih.product a

theorem F.sum {v : α → ℕ → Fraction} {k : ℕ} (a : ∀ i < k, F E (fun x ↦ v x i)) :
    F E (fun x ↦ sumQ (v x) k) := by
  induction k with
  | zero => exact F.const (Parts.integer 0)
  | succ k ih => exact (ih (fun i hi ↦ a i (by omega))).plus (a k (by omega))

namespace Grid
variable (h : Grid E N s)
include h

theorem block (d : Num E e) :
    Num E (fun x ↦ Level.floorBlock (Level.width (N x) 2) (e x)) :=
  ((d.sub (Num.const 1)).div h.width).mul h.width

theorem horizontal (d : Z E f) (j : Num E n) :
    Z E (fun x ↦ Short.horizontal (N x) (f x) (Level.denominator (N x)) (n x)) := by
  have t := d.sub ((d.round h.grid.val).mul h.grid.val)
  exact (((t.mul j.val).mul (Z.const 16384)).mul (h.radius.val.pow 3)).round h.grid.val

theorem vertical (j : Num E n) :
    Z E (fun x ↦ Short.vertical (N x) (n x)) := by
  have t := ((Z.const 2).mul h.precision.val).add (Z.const 69)
  exact (((t.mul j.val).mul (Z.const 16384)).mul (h.radius.val.pow 3)).round
    ((Z.const 9).mul h.modulus)

theorem rate : F E (fun x ↦ Parts.rate (N x) (s x)) :=
  ⟨(Z.const 9).mul h.sample.val,((Z.const 2).mul h.precision.val).add (Z.const 69),
    (Z.const 9).mul h.grid.val⟩

theorem localZ (a : F E u) (c : V E z) :
    F E (fun x ↦ Parts.localZ (N x) (u x) (z x)) :=
  (a.product (F.integer ((Z.const 8192).mul (h.radius.val.pow 3)))).minus
    (F.dyadic (b := fun _ ↦ 1) c (Z.const (2^1)))

theorem coords (l : Num E n) :
    F E (fun x ↦ (Parts.coords (N x) (s x) (n x)).1) ∧
    F E (fun x ↦ (Parts.coords (N x) (s x) (n x)).2) := by
  have z := h.sample.val.mul l.val
  have a := (h.rate.product (F.integer l.val)).minus (F.integer (z.round h.grid.val))
  have b := (h.rate.minus (F.integer (h.sample.val.round h.grid.val))).product
    (F.integer h.width.val)
  let t := fun x ↦ Short.key (N x) (s x) (Level.denominator (N x)) (n x)
  have c : V E (fun x ↦ (t x).1) := ⟨h.horizontal z (Num.const 1),h.vertical l⟩
  have d : V E (fun x ↦ (t x).2) := ⟨h.horizontal h.sample.val h.width,h.vertical h.width⟩
  exact ⟨h.localZ a c,h.localZ b d⟩

end Grid

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
