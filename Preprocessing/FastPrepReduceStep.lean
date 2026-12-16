import FastPrepAtlasReady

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


namespace Reduction
open TransferWidth (Scalar)
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' d : α → ℕ}
variable {a₀ D₀ : ℤ} {u₀ v₀ : VecZ} {L H : ℕ}

theorem le (h : Z E f) (g' : Z E g) : Z E (fun x ↦ if f x ≤ g x then 1 else 0) :=
  Z.eq (Sorting.flagLe h g') (by intro x; simp only [decide_eq_true_eq])

theorem maximum (h : Z E f) (g' : Z E g) : Z E (fun x ↦ max (f x) (g x)) :=
  (Z.select (le h g') g' h).eq (fun _ ↦ (max_def ..).symm)

theorem minimum (h : Z E f) (g' : Z E g) : Z E (fun x ↦ min (f x) (g x)) :=
  (Z.select (le h g') h g').eq (fun _ ↦ (min_def ..).symm)

theorem quotient (h : Z E f) (g' : Z E g) : Z E (fun x ↦ Strip.quotient (f x) (g x)) :=
  Z.select (g'.lt (Z.const 0)) (h.neg.round g'.neg)
    (Z.select (g'.equal (Z.const 0)) (Z.const 0) (h.round g'))

structure Data (E : α → ι → ℤ) (a' D' : α → ℤ) (m' : α → ℕ) : Prop where
  slope : Z E a'
  scale : Z E D'
  size : Num E m'

namespace Data

theorem ordinate (h : Data E a' D' m') (a : V E u') :
    Z E (fun x ↦ Strip.ordinate (a' x) (D' x) (m' x) (u' x)) :=
  ((Z.const 4).mul (h.size.val.pow 2)).mul ((h.slope.mul a.re).sub (h.scale.mul a.im))

theorem norm (h : Data E a' D' m') (a : V E u') :
    Z E (fun x ↦ Strip.normZ (a' x) (D' x) (m' x) (u' x)) :=
  maximum (a.re.abs.mul h.scale) (h.ordinate a).abs

theorem pivot (h : Data E a' D' m') (a : V E u') (b : V E v') :
    Z E (fun x ↦ Strip.pivotInt (a' x) (D' x) (m' x) (u' x) (v' x)) :=
  Z.select (le (h.ordinate a).abs (a.re.abs.mul h.scale))
    (quotient b.re a.re) (quotient (h.ordinate b) (h.ordinate a))

end Data
end Reduction
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
