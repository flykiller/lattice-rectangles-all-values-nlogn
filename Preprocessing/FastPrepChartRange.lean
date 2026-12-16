import FastPrepReduceBasis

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

theorem span (h : Reduction.Data E a' D' m') (a : V E u') (b : Z E f) (hr : Num E r) :
    V E (fun x ↦ Strip.interval (a' x) (D' x) (m' x) (r x) (f x) (u' x)) := by
  have t := (b.mul ((h.scale.mul a.im).sub (h.slope.mul a.re))).mul h.size.val
  have g := hr.val.mul (h.norm a)
  have d := h.scale.mul h.size.val
  exact ⟨((g.sub t).div d).neg,(t.add g).div d⟩

theorem extent (h : V (env W) u') : Num (env W) (fun x ↦ Strip.extent (u' x)) := by
  have a := (h.im.sub h.re).toNat
  have w := shift (clog a) (sizedLog a)
  apply (Num.select (a.val.equal (Z.const 0)) (Num.const 0) w).eq
  intro x
  simp only [Strip.extent,Nat.cast_eq_zero]

theorem origin (a : V E u') (b : V E v') (t : Z E f) (r : Z E g) :
    V E (fun x ↦ (f x*(u' x).1+g x*(v' x).1,f x*(u' x).2+g x*(v' x).2)) :=
  ⟨(t.mul a.re).add (r.mul b.re),(t.mul a.im).add (r.mul b.im)⟩

theorem Input.chart (h : Input W s' m') (hl : Num W.env l') (r' : α → ℕ) :
    Chart (env W) (fun x ↦ Strip.chart (W.N x) (s' x) (m' x) (l' x) (r' x)) := by
  obtain ⟨a,b⟩ := h.basis
  have t := number hl
  have r := number h.grid.radius
  have i := span h.longer b t.val r
  have j := span h.longer a t.val.neg r
  exact ⟨extent i,extent j,a.re,b.re,origin a b i.re j.re,a.im,b.im⟩

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
