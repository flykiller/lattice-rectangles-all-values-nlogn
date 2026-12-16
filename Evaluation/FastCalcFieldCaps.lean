import FastCalcRowCaps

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
variable {N s a b y z : α → ℕ} {u : α → PreparedZ}

structure PlanCaps (E : α → ι → ℤ) (u : α → PreparedZ) : Prop where
  chart : Num E (fun x ↦ maxChart (u x).plans)
  box : Num E (fun x ↦ boxCap (u x).boxes)

theorem triBound (ha : Num E a) (hb : Num E b) (i : ℕ) :
    Num E (fun x ↦ tri (a x) (b x) i) := by
  have t := Num.const (E := E) 3
  unfold tri
  apply Num.total
  intro j _
  have g := (t.mul ((t.mul ha).pow j)).mul ((t.mul ha).pow (i-j))
  exact (t.mul ((t.mul g).mul (Num.const (i.choose j)))).mul hb

theorem poleBound (ha : Num E a) (hb : Num E b) (hr : Num E n) (k q : ℕ) (e : Fin 2) :
    Num E (fun x ↦ poleMax k q (a x) (b x) (n x) e) := by
  have t := Num.const (E := E) 3
  unfold poleMax
  apply Num.mul (t.mul ((t.mul hr).pow (e.val+1)))
  apply Num.total
  intro i _
  exact (Num.const (3*(Fields.signed (Fields.inverseCoeff k e i)).cap)).mul (triBound ha hb i)

theorem Grid.poly (g : Grid E N s) (hm : Num E m) (ha : Num E a) (hb : Num E b) (hz : Num E z)
    (k : ℕ) : Num E (fun x ↦ polyMax k (N x) (m x) (a x) (b x) (z x)) := by
  have t := Num.const (E := E) 3
  have r := (Num.const 16).mul g.radius
  unfold polyMax
  apply Num.total
  intro i _
  apply Num.mul (t.mul ((t.mul hm).mul (r.pow i)))
  apply Num.mul (t.mul ((t.mul hz).pow i))
  apply Num.total
  intro j _
  exact (Num.const (3*i.choose j)).mul (triBound ha hb j)

theorem Grid.offsetCap (g : Grid E N s) (ha : Num E a) :
    Num E (fun x ↦ Online.offsetCap (N x) (a x)) := by
  have t := (ha.mul ha).add (ha.mul ha)
  have f : Num E (fun x ↦ 2^Box.bits (N x)) := g.fine.eq (by simp)
  have snap := ((Num.const 2).mul (t.mul f)).add t
  exact (((Num.const 3).mul ha).mul (Num.const 1)).add (snap.add snap)

theorem Grid.axisMax (g : Grid E N s) (hm : Num E m) (hy : Num E y) (hb : Num E b)
    (k q : ℕ) (w : Bool) :
    Num E (fun x ↦ Online.axisMax k q (N x) (m x) (y x) (b x) w) := by
  have v := (g.phaseCap hy hy).mul hy
  have r₀ := Num.const (E := E) 1
  have t := Num.const (E := E) 3
  have r := (t.mul (((g.center.mul r₀).pow 1).add r₀)).mul r₀
  have b₂ := hb.add hb
  have j := poleBound (g.offsetCap v) b₂ r k q (if w then 1 else 0)
  have z := g.poly hm (g.offsetCap v) b₂ ((Num.const (3*8)).mul v) k
  exact (t.mul ((t.mul hy).mul r₀)).mul (j.add z)

theorem PlanCaps.endpoint (d : PlanCaps E u) (g : Grid E N s) (hm : Num E m)
    (k q : ℕ) (w : Bool) :
    Num E (fun x ↦ endpointCap k q (N x) (m x) (u x) w) := by
  have t := g.axisMax hm d.chart d.box k q w
  have v := (t.add t).add t
  exact (v.add v).add v

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
