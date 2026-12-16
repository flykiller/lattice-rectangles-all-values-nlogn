import FastCalcFrame

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Regular Fields Level
variable {N s b : α → ℕ} {u v : α → Interp.Ball} {C : α → ChartZ}
variable {T : α → Fields.Bank} {k q : ℕ} {a : α → Array AxisData} {frame : α → Fields.Frame}

structure Planes (E : α → ι → ℤ) (k q : ℕ) (a : α → Array AxisData) : Prop where
  poles : ∀ (l : Fin 3) (e : Fin 2), ∀ i < q, ∀ j ≤ i,
    V E (fun x ↦ poleAt (a x) l.val e.val i j)
  regular : ∀ l : Fin 3, ∀ i < k, ∀ j ≤ i, ∀ r ≤ j,
    V E (fun x ↦ regularAt (a x) l.val i j r)

theorem triangle {read : α → ℕ → VecZ} {i : ℕ}
    (hb : Z E (fun x ↦ 2^b x)) (hu : B E u) (hv : B E v)
    (r : ∀ j ≤ i, V E (fun x ↦ read x j)) :
    B E (fun x ↦ Fields.triangleZ (b x) (u x) (v x) i (read x)) := by
  unfold Fields.triangleZ
  apply B.sum
  intro j hj
  have t := ((hu.power j).product (hv.power (i-j))).product (B.const (natZ (i.choose j)))
  exact t.product (B.exactZ (r j (by omega)) hb)

namespace Planes
variable (d : Planes E k q a) (hb : Z E (fun x ↦ 2^b x)) (f₀ : FrameData E frame)
include d hb f₀

theorem pole (l : Fin 3) (e : Fin 2) :
    B E (fun x ↦ Fields.poles k q (b x) (a x) l (frame x) e) := by
  unfold Fields.poles
  apply B.product (f₀.inv.power (e.val+1))
  apply B.sum
  intro i hi
  have t := triangle (read := fun x ↦ poleAt (a x) l.val e.val i)
    hb f₀.xcoord f₀.ycoord (d.poles l e i hi)
  exact (B.const (signed (inverseCoeff k e i))).product t

theorem plane (l : Fin 3) (i : ℕ) (hi : i < k) :
    B E (fun x ↦ Fields.plane (b x) (a x) l (frame x).x (frame x).y i) := by
  unfold Fields.plane
  apply B.sum
  intro j hj
  have t := triangle (read := fun x ↦ regularAt (a x) l.val i j)
    hb f₀.xcoord f₀.ycoord (d.regular l i hi j (by omega))
  exact (B.const (natZ (i.choose j))).product t

theorem series (l : Fin 3) (t : FieldData E k T) :
    B E (fun x ↦ Fields.regular k (b x) (a x) l (frame x) (T x)) := by
  unfold Fields.regular
  apply B.sum
  intro i hi
  exact (t.poly.data i hi).product ((f₀.zcoord.power i).product (d.plane hb f₀ l i hi))

theorem axis (h : Grid E N s) (c : Chart E C) (t : FieldData E k T) (w p : Bool) (l : Fin 3) :
    B E (fun x ↦ Fields.axis k q (N x) (b x) w p (C x) (a x) l (frame x) (T x)) := by
  have y := c.weights h p l
  have z := d.series hb f₀ l t
  cases w
  · exact y.product ((d.pole hb f₀ l 0).neg.plus z)
  · exact y.product ((d.pole hb f₀ l 1).plus z)

omit f₀ in
theorem box (h : Grid E N s) (c : Chart E C) (t : FieldData E k T) (w p : Bool) :
    B E (fun x ↦ Fields.box k q (N x) (s x) (b x) w p (C x) (a x) (T x)) := by
  have z := d.axis hb (t.frame h c) h c t w p
  exact ((z 0).plus (z 1)).plus (z 2)

end Planes

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
