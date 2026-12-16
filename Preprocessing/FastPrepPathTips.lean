import FastPrepPathTags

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

theorem walk (h : V E u') (b : Z E f) (j : Num E n) :
    Z E (fun x ↦ Nodal.walk (u' x) (f x) (n x)) :=
  Z.select (b.lt (Z.const 0)) (h.im.sub j.val) (h.re.add j.val)

theorem position (h : LineView E path) (t : V E u') (j : Num E n) :
    Num E (fun x ↦ (Nodal.coord (path x) (Nodal.walk (u' x) (path x).dx (n x))).toNat) :=
  (h.x.add (h.dx.mul (walk t h.dx j))).toNat

theorem tips (h : LineView E path) (t : V E u') :
    Tags E (fun x ↦ pathTips (path x) (u' x)) := by
  have n : Num E (fun x ↦ lengthI (u' x)) :=
    ((t.im.sub t.re).add (Z.const 1)).toNat
  have fst := position h t (Num.const 0)
  have snd := position h t (Num.const 1)
  have last := position h t (n.sub (Num.const 1))
  have test : Z E (fun x ↦ if lengthI (u' x) ≤ 0 then 1 else 0) :=
    Z.eq (Sorting.natLe n (Num.const 0)) (by intro; simp only [decide_eq_true_eq])
  have single : Z E (fun x ↦ if lengthI (u' x) = 0+1 then 1 else 0) :=
    Z.eq (Sorting.natEq n (Num.const 1)) (by intro; simp only [decide_eq_true_eq])
  exact Tags.select (t.im.lt t.re) Tags.empty
    (Tags.select (h.dx.equal (Z.const 0)) (Tags.one h.x.toNat)
      (Tags.select test Tags.empty (Tags.select single (Tags.one fst) (Tags.many fst snd last))))

theorem Input.tips (h : Input W s' m') (hl : Num W.env l') (hr : Num W.env r') :
    Tags (env W) (fun x ↦ Strip.tips (W.N x) (s' x) (m' x) (l' x) (r' x)
      (Strip.chart (W.N x) (s' x) (m' x) (l' x) (r' x))) := by
  have g := along (h.chart hl r')
  exact Charts.tips g (limits g (number hl) (number hr) h.longer (number h.grid.radius))

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
