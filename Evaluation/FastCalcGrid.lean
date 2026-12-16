import FastCalcBall

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

variable {N s a b : α → ℕ} {u : α → VecZ} {r : α → Row}

/-- Parameters shared by all four calls. The powers used for fixed-point
    rescaling are themselves integers, prepared once and then read. -/
structure Grid (E : α → ι → ℤ) (N s : α → ℕ) : Prop where
  sample : Num E s
  precision : Num E (fun x ↦ Nat.clog 2 (N x+2))
  root : Num E (fun x ↦ (N x).sqrt)
  grid : Num E (fun x ↦ Level.denominator (N x))
  radius : Num E (fun x ↦ Short.radius (N x))
  width : Num E (fun x ↦ Short.width (N x))
  fine : Z E (fun x ↦ 2^Box.bits (N x))

structure LineData (E : α → ι → ℤ) (r : α → Row) : Prop where
  start : Num E (fun x ↦ (r x).start)
  step : Num E (fun x ↦ (r x).step)
  last : Num E (fun x ↦ (r x).last)
  base : Z E (fun x ↦ (r x).base)
  delta : Z E (fun x ↦ (r x).delta)

theorem shiftAdd (ha : Z E (fun x ↦ 2^a x)) (hb : Z E (fun x ↦ 2^b x)) :
    Z E (fun x ↦ 2^(a x + b x)) :=
  (ha.mul hb).eq (fun _ ↦ (pow_add ..).symm)

namespace Grid
variable (h : Grid E N s)
include h

theorem modulus : Z E (fun x ↦ Short.modulus (N x)) :=
  h.grid.val.eq (by simp [Short.modulus,Level.denominator])

theorem phase (i : Num E n) (v : Z E f) :
    V E (fun x ↦ Series.rawPhase (N x) (s x) (Level.denominator (N x)) (n x) (f x)) :=
  ⟨((i.val.mul (((Z.const 2).mul h.precision.val).add (Z.const 69))).mul h.grid.val).neg,
    (((h.sample.val.mul i.val).sub (v.mul h.grid.val)).mul (Z.const 9)).mul h.modulus⟩

theorem weight (i : Num E n) (p : Bool) :
    B E (fun x ↦ Interp.weight (N x) p (n x)) := by
  cases p
  · exact B.const (Interp.rational 1 1)
  · exact B.rational i h.root

theorem slope (t : LineData E r) (p : Bool) :
    B E (fun x ↦ Interp.slopeZ (N x) p (r x)) := by
  cases p
  · exact B.const (Interp.rational 0 1)
  · exact B.rational t.step h.root

end Grid

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
