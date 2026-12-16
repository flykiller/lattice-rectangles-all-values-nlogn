import FastCalcPrecision

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Level
variable {N s a b g : α → ℕ}

theorem V.twoPi (ha : Shift E a)
    (hp : V E (fun x ↦ Series.piCode.eval (a x+extra (2+4+1)))) :
    V E (fun x ↦ (Digits.mul (num 2) Series.piCode).eval (a x)) := by
  have t := Shift.const (E := E) (extra (2+4+1))
  have u := (Approx.number (Num.const 2)) _ (ha.add t)
  exact (u.mul hp).shrink (t.add (ha.add t)).val

def commonBits (a : ℕ) := a + extra (2*4+1+1) + extra (2+4+1)

theorem Grid.common (h : Grid E N s) (ha : Shift E a)
    (hp : V E (fun x ↦ Series.piCode.eval (commonBits (a x)))) :
    V E (fun x ↦ (Regular.common (N x)).eval (a x)) := by
  have t := Shift.const (E := E) (extra (2*4+1+1))
  have p := V.twoPi (ha.add t) hp
  have u := (Approx.number h.center).inv (n := fun _ ↦ 1) (Shift.const (extra (2*1*1)))
  exact (p.mul (u _ (ha.add t))).shrink (t.add (ha.add t)).val

theorem baseValue (hg : Num E g) (ha : Shift E a)
    (hr : Shift E (fun x ↦ extra (g x+1+1)))
    (hp : V E (fun x ↦ Series.piCode.eval (a x+extra (g x+1+1)+extra 2+extra (2+4+1)))) :
    V E (fun x ↦ (Center.base (g x)).eval (a x)) := by
  have t := ha.add hr
  have z := t.add (Shift.const (extra 2))
  have y := (V.twoPi z hp).recipDigit t z
  exact (((Approx.number hg) _ t).mul y).shrink (hr.add t).val

structure Guards (E : α → ι → ℤ) (g : α → ℕ) : Prop where
  outer : Shift E (fun x ↦ extra (g x+g x+1))
  inner : Shift E (fun x ↦ extra (g x+1+1))

theorem Num.guards (hg : Num E g) :
    ComputesExtra E (fun x ↦ g x+g x+1) ∧ ComputesExtra E (fun x ↦ g x+1+1) :=
  ⟨((hg.add hg).add (Num.const 1)).computeExtra,
    ((hg.add (Num.const 1)).add (Num.const 1)).computeExtra⟩

theorem centerScales (hg : Num E g) (hb : Shift E b) (t : Guards E g)
    (hp : V E (fun x ↦ Series.piCode.eval (Center.piBits (g x) (b x)))) :
    Scales E (fun x ↦ Center.twice (Center.base (g x)) (b x+2)) := by
  have ha := hb.add (Shift.const 2)
  have f := baseValue hg (ha.add t.outer) t.inner hp
  refine Scales.twice (c := fun x ↦ extra (g x+g x+1)) ?_ f ha.val t.outer.val
  intro x
  simp only [Center.base,Digits.mul,Digits.num,Digits.inv,Nat.mul_one]

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
