import FastCalcApprox

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

variable {N s b i : α → ℕ} {u : α → VecZ} {T : α → Single.Bank}

structure PointScale (E : α → ι → ℤ) (N b : α → ℕ) : Prop where
  unit : Shift E b
  first : Shift E (fun x ↦ extra (1+2*N x+1))
  second : Shift E (fun x ↦ extra (1*(2*N x)+2*N x+1))
  reciprocal : Shift E (fun x ↦ extra (2*(2*N x)*(2*N x)))

structure PointSource (E : α → ι → ℤ) (N s i : α → ℕ) (T : α → Single.Bank) : Prop where
  mag : V E (fun x ↦ (T x).magnitudes.getD (i x) 0)
  rot : V E (fun x ↦ (T x).rotations.getD ((s x*i x)%Level.denominator (N x)) 0)

namespace PointScale
variable (h : PointScale E N b)
include h

theorem needed : Shift E (fun x ↦ Single.needed (N x) (b x)) :=
  ((((h.unit.add h.second).add h.first).add h.reciprocal).add
      (Shift.const 3)).add (Shift.const 2)

theorem read (t : PointSource E N s i T) :
    V E (fun x ↦ Single.readPoint (N x) (s x) (Single.needed (N x) (b x)) (i x) (T x)) := by
  have c := Shift.const (E := E) (extra 3)
  exact (t.mag.mul t.rot).shrink (c.add (h.needed.add c)).val

theorem kernel (t : V E u) (w : Bool) :
    Approx E (fun x ↦ Single.kernelAt (N x) w (Single.frozen (Single.needed (N x) (b x))
      (u x))) := by
  have z := Approx.frozen t h.needed
  have inv := ((Approx.number (Num.const 1)).sub z).inv (n := fun x ↦ 2*N x) h.reciprocal
  have geom := z.mul inv h.first
  cases w
  · exact geom
  · exact geom.mul inv h.second

theorem query (t : PointSource E N s i T) (j : Num E i) (w : Bool) :
    V E (fun x ↦ Single.query (N x) (s x) (b x) (i x) w (T x)) := by
  have e := (j.val.equal (Z.const 0)).eq
    (g := fun x ↦ if i x = 0 then 1 else 0) (fun x ↦ by simp)
  exact V.select e (V.const 0) ((h.kernel (h.read t) w) b h.unit)

end PointScale

theorem scalar {k c : α → ℕ} (h : Grid E N s) (j : Num E i)
    (u : PointScale E N (fun x ↦ Single.bits (k x) (c x)))
    (t : PointSource E N s i T) (w p : Bool) :
    F E (fun x ↦ Single.term (N x) (s x) (k x) (c x) (i x) w p (T x)) :=
  ((h.weight j p).product (B.exactZ (u.query t j w) u.unit.val)).out

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
