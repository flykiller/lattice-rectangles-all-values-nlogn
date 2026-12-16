import FastCalcPacket

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Fields
variable {N s a b : α → ℕ} {u v : α → VecZ} {C : α → ChartZ}
variable {T : α → Fields.Bank} {k : ℕ}

structure Chart (E : α → ι → ℤ) (C : α → ChartZ) : Prop where
  A : Num E (fun x ↦ (C x).s.A)
  B : Num E (fun x ↦ (C x).s.B)
  a : Z E (fun x ↦ (C x).s.a)
  b : Z E (fun x ↦ (C x).s.b)
  origin : V E (fun x ↦ (C x).o)
  j : Z E (fun x ↦ (C x).j)
  k : Z E (fun x ↦ (C x).k)

structure FieldData (E : α → ι → ℤ) (k : ℕ) (T : α → Fields.Bank) : Prop where
  poly : Coeff E k (fun x ↦ (T x).poly)
  inv : B E (fun x ↦ (T x).invScale)

structure FrameData (E : α → ι → ℤ) (v : α → Fields.Frame) : Prop where
  xcoord : B E (fun x ↦ (v x).x)
  ycoord : B E (fun x ↦ (v x).y)
  zcoord : B E (fun x ↦ (v x).z)
  inv : B E (fun x ↦ (v x).inv)

theorem fieldBank {v : α → Fin k → VecZ} (h : Grid E N s)
    (ha : Z E (fun x ↦ 2^a x)) (hb : Z E (fun x ↦ 2^b x))
    (hv : ∀ i, V E (fun x ↦ v x i))
    (hu : Roots E (fun x ↦ Interp.roots k (a x)))
    (hc : V E (fun x ↦ (Regular.common (N x)).eval (a x)))
    (ht : Scales E (fun x ↦ Center.prepare (N x) (Level.denominator (N x)) (a x))) :
    FieldData E k (fun x ↦ Fields.build k (N x) (a x) (b x) (v x)) :=
  ⟨Calc.build h ha hb hv hu hc,ht.ball h ha h.grid 1⟩

theorem Grid.axis (h : Grid E N s) (d : Z E f) (j : Z E g) (w : Num E n) :
    V E (fun x ↦ Box.axis (N x) (s x) (Level.denominator (N x)) (f x) (g x) (n x)) := by
  have t := ((Z.const 2).mul h.precision.val).add (Z.const 69)
  have y := ((h.sample.val.mul d).sub (j.mul h.grid.val)).mul (Z.const 9)
  exact ⟨((d.neg.mul t).mul h.grid.val).mul w.val,(y.mul h.modulus).mul w.val⟩

theorem Grid.snap (h : Grid E N s) (l : V E u) (r : V E v) :
    V E (fun x ↦ Box.snap (N x) (u x) (v x)) := by
  have t := F.ratioZ l r
  let z := fun x ↦ Series.ratioZ (u x) (v x)
  let pair := fun x ↦ (Fixed.nearest ((z x).re*2^Box.bits (N x)) (z x).den,
    Fixed.nearest ((z x).im*2^Box.bits (N x)) (z x).den)
  have p : V E pair := ⟨(t.re.mul h.fine).round t.den,(t.im.mul h.fine).round t.den⟩
  exact V.select (t.den.equal (Z.const 0)) (V.const (0,0)) p

theorem Grid.offset (h : Grid E N s) (l : V E u) (r : V E v) :
    B E (fun x ↦ Fields.offset (N x) (u x) (v x)) :=
  ((B.vec l).product (B.recip r)).plus ((B.exactZ (h.snap l r) h.fine).neg)

theorem FieldData.frame (t : FieldData E k T) (h : Grid E N s) (c : Chart E C) :
    FrameData E (fun x ↦ Fields.frame (N x) (s x) (T x) (C x)) := by
  have v := h.axis c.a c.j c.A
  have scale : B E (fun x ↦ ⟨(T x).poly.scale,8⟩) := ⟨t.poly.scale,Num.const 8⟩
  exact ⟨h.offset (h.axis c.origin.re c.origin.im (Num.const 1)) v,
    h.offset (h.axis c.b c.k c.B) v,scale.product (B.vec v),t.inv.product (B.recip v)⟩

theorem Chart.weights (c : Chart E C) (h : Grid E N s) (p : Bool) (j : Fin 3) :
    Calc.B E (fun x ↦ Fields.weights (N x) (C x) p j) := by
  cases p
  · exact B.const (Regular.natZ (if j.val = 0 then 1 else 0))
  · have w := B.rational (Num.const 1) h.root
    fin_cases j
    · exact (B.signed c.origin.re).product w
    · exact (B.signed c.a).product w
    · exact (B.signed c.b).product w

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
