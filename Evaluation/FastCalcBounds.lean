import FastCalcSide
import FastOnlineRows

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Online Level
variable {N s a b : α → ℕ} {u : α → VecZ} {k : ℕ}

theorem Num.max (l : Num E a) (r : Num E b) : Num E (fun x ↦ Max.max (a x) (b x)) :=
  (l.add (r.sub l)).eq (fun x ↦ by omega)

theorem Num.total {u : α → ℕ → ℕ} (a : ∀ i < k, Num E (fun x ↦ u x i)) :
    Num E (fun x ↦ Regular.total (u x) k) := by
  induction k with
  | zero => exact Num.const 0
  | succ k ih => exact (ih (fun i hi ↦ a i (by omega))).add (a k (by omega))

theorem V.mag (v : V E u) : Num E (fun x ↦ Online.mag (u x)) := v.bound

theorem Column.charge {h : Fin k → Fin Nodal.orders} {z : α → Words.Vector}
    (d : Column E h z) : Num E (fun x ↦ Interp.charge k (z x ∘ h)) :=
  (Num.const k).mul (V.mass (u := fun x ↦ z x ∘ h) d)

theorem Chart.size {c : α → ChartZ} (h : Chart E c) :
    Num E (fun x ↦ chartSize (c x)) := by
  have t := ((((Num.const 1).add h.A).add h.B).add h.a.natAbs).add h.b.natAbs
  exact (((t.add h.j.natAbs).add h.k.natAbs).add h.origin.re.natAbs).add h.origin.im.natAbs

theorem Chart.transpose {c : α → ChartZ} (h : Chart E c) :
    Chart E (fun x ↦ transposeZ (c x)) :=
  ⟨h.B,h.A,h.b,h.a,h.origin,h.k,h.j⟩

theorem Chart.both {c : α → ChartZ} (h : Chart E c) :
    Num E (fun x ↦ max (chartSize (c x)) (chartSize (transposeZ (c x)))) :=
  h.size.max h.transpose.size

namespace Grid
variable (h : Grid E N s)
include h

theorem phaseCap (i : Num E a) (d : Num E b) :
    Num E (fun x ↦ Online.phaseCap (N x) (a x) (b x)) := by
  have t := ((Num.const 2).mul h.precision).add (Num.const 69)
  have f := (h.grid.mul i).add (d.mul h.grid)
  exact ((i.mul t).mul h.grid).add ((f.mul (Num.const 9)).mul h.modulus.natAbs)

theorem angle : Num E (fun x ↦ angleCap (N x)) := by
  have t := (Num.const 2).mul (h.grid.add (Num.const 1))
  have g := ((Num.const 16).mul h.root).mul ((Num.const 2).mul h.root)
  exact ((h.grid.add h.grid).add (t.mul g)).add (Num.const 1)

theorem tag : Num E (fun x ↦ tagCap (N x)) :=
  ((Num.const 2).mul (h.angle.mul h.root)).add h.angle

theorem indexCap : Num E (fun x ↦ Online.indexCap (N x)) :=
  h.root.add (h.root.mul h.root)

theorem component : Num E (fun x ↦ componentCap (N x)) := by
  have step := h.tag.add ((h.tag.add h.tag).mul h.root)
  have span := h.phaseCap h.indexCap step
  have d := (span.mul span).add (span.mul span)
  exact span.max (d.add d)

theorem divCap (i : Num E a) : Num E (fun x ↦ Online.divCap (N x) (a x)) := by
  have v := h.component
  have x := ((i.mul v).add (i.mul v)).mul (h.indexCap.add (Num.const 1))
  have y := (Num.const 4).mul (h.root.add (Num.const 1))
  exact ((Num.const 2).mul x).add (y.mul ((v.mul v).add (v.mul v)))

theorem center : Num E (fun x ↦ Center.size (N x) (denominator (N x))) :=
  ((Num.const 9).mul h.grid).mul h.grid

end Grid

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
