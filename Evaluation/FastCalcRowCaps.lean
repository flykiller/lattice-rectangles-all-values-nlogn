import FastCalcBounds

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
variable {N s a b : α → ℕ} {k : ℕ} {h : Fin k → Fin Nodal.orders}
variable {t : α → RowTables} {store : α → Series.Tables} {kernel : α → Center.Kernel}

structure TailCaps (E : α → ι → ℤ) (h : Fin k → Fin Nodal.orders)
    (t : α → Series.Tables) : Prop where
  plain : Num E (fun x ↦ seriesCap k h (t x).plain)
  weighted : Num E (fun x ↦ seriesCap k h (t x).weighted)

structure RowCaps (E : α → ι → ℤ) (h : Fin k → Fin Nodal.orders) (t : α → RowTables) : Prop where
  factors : Scales E (fun x ↦ (t x).kernel.weights)
  first : TailCaps E h (fun x ↦ (t x).first)
  second : TailCaps E h (fun x ↦ (t x).second)
  powers : Num E (fun x ↦ Online.square id (t x).powers)

theorem TailCaps.packet (d : TailCaps E h store) (g : Grid E N s)
    (sc : Scales E (fun x ↦ (kernel x).weights)) (i : ℕ) :
    Num E (fun x ↦ packetCap k h (N x) i (kernel x) (store x)) := by
  have one := Num.const (E := E) 1
  have three := Num.const (E := E) 3
  have v := ((three.mul (g.indexCap.add one)).mul d.plain).add
    ((three.mul g.root).mul d.weighted)
  have f := (three.mul (((g.center.mul one).pow i).add one)).mul one
  have a := g.divCap (sc.choose i).mag
  have w := (three.mul f).mul v
  exact (w.add (a.add a)).add w

theorem RowCaps.rotate (d : RowCaps E h t) (g : Grid E N s) :
    Num E (fun x ↦ rotateCap k h (N x) (t x)) :=
  (d.second.packet (kernel := fun x ↦ (t x).kernel) g d.factors 2).max
    (d.first.packet (kernel := fun x ↦ (t x).kernel) g d.factors 1)

theorem RowCaps.regular (d : RowCaps E h t) (g : Grid E N s) (hm : Num E m) :
    Num E (fun x ↦ regularCap k (N x) (m x) (t x)) := by
  have three := Num.const (E := E) 3
  have a := (three.mul (Num.const 8)).mul (g.phaseCap g.root (g.tag.add g.tag))
  have b := ((three.mul (g.root.add (Num.const 1))).mul d.powers).add
    ((three.mul g.root).mul d.powers)
  have r := (Num.const 16).mul g.radius
  unfold regularCap
  dsimp only
  apply Num.total
  intro j _
  apply Num.mul (three.mul ((three.mul hm).mul (r.pow j)))
  apply Num.total
  intro i _
  have z := (three.mul ((three.mul ((three.mul a).pow i)).mul ((three.mul a).pow (j-i)))).mul
    (Num.const (j.choose i))
  exact (three.mul z).mul b

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
