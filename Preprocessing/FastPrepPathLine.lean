import FastPrepChartWords

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Charts
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' s' l' r' : α → ℕ}
variable {C' : α → ChartZ}
open Cells.Setup.Frame

open Line.Nodal
variable {path : α → Nodal.Path} {tip t' : α → Tips} {cond : α → Prop}

structure LineView (E : α → ι → ℤ) (path : α → Nodal.Path) : Prop where
  x : Z E (fun y ↦ (path y).x)
  y : Z E (fun y ↦ (path y).y)
  dx : Z E (fun y ↦ (path y).dx)
  dy : Z E (fun y ↦ (path y).dy)
  last : Num E (fun y ↦ (path y).last)

theorem along (h : Chart E C') : LineView E (fun x ↦ Nodal.along (C' x)) := by
  have t := Sorting.natEq h.A (Num.const 0)
  refine ⟨h.origin.re.eq ?_,h.origin.im.eq ?_,(Z.select t h.b h.a).eq ?_,
    (Z.select t h.k h.j).eq ?_,(Num.select t h.B h.A).eq ?_⟩
  all_goals
    intro x
    by_cases hc : (C' x).s.A = 0 <;> simp [Nodal.along,hc]

theorem cut (h : V E u') (a : Z E f) (b : Z E g) :
    V E (fun x ↦ Strip.cut (u' x) (f x) (g x)) := by
  have u : V E (fun x ↦ ((u' x).1,min (u' x).2 (-(f x / g x)-1))) :=
    ⟨h.re,Reduction.minimum h.im ((a.div b).neg.sub (Z.const 1))⟩
  have v : V E (fun x ↦ (max (u' x).1 (f x / (-g x)+1),(u' x).2)) :=
    ⟨Reduction.maximum h.re ((a.div b.neg).add (Z.const 1)),h.im⟩
  exact V.select ((Z.const 0).lt b) u
    (V.select (b.lt (Z.const 0)) v (V.select (a.lt (Z.const 0)) h (V.const (1,0))))

theorem limits (h : LineView E path) (l : Num E l') (r : Num E r')
    (g : Reduction.Data E a' D' m') (a : Num E n) :
    V E (fun x ↦ Strip.limits (path x) (l' x) (r' x) (a' x) (D' x) (m' x) (n x)) := by
  have init : V E (fun x ↦ (0,((path x).last:ℤ))) := ⟨Z.const 0,h.last.val⟩
  have i := cut init (l.val.sub h.x) h.dx.neg
  have j := cut i ((h.x.sub r.val).sub (Z.const 1)) h.dx
  have u := (Z.const 2).mul g.size.val
  have c := u.mul ((g.slope.mul h.x).sub (g.scale.mul h.y))
  have b := u.mul ((g.slope.mul h.dx).sub (g.scale.mul h.dy))
  have t := a.val.mul g.scale
  exact cut (cut j (c.sub t) b) (c.neg.sub t) b.neg

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
