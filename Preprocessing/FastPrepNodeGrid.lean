import FastPrepBookRead
import FastReadNear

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


namespace Node
open Cells.Setup.Frame
variable {ι : Type} {E : α → ι → ℤ}
variable {d' e' i' j' s' m' l' r' a' b' c' : α → ℕ} {k' : ℕ}
variable {C' : α → ChartZ}

structure Rational (E : α → ι → ℤ) (n s m : α → ℕ) : Prop extends Grid E n s where
  den : Num E m

namespace Rational
variable (h : Rational E n s' m')
include h

theorem horizontal (d : Z E f) (j : Num E t) :
    Z E (fun x ↦ Short.horizontal (n x) (f x) (m' x) (t x)) := by
  have t := d.sub ((d.round h.den.val).mul h.den.val)
  exact (((t.mul j.val).mul (Z.const 16384)).mul (h.radius.val.pow 3)).round h.den.val

theorem axis (d : Z E f) (j : Z E g) (w : Num E t) :
    V E (fun x ↦ Box.axis (n x) (s' x) (m' x) (f x) (g x) (t x)) := by
  have t := ((Z.const 2).mul h.precision.val).add (Z.const 69)
  have y := ((h.sample.val.mul d).sub (j.mul h.den.val)).mul (Z.const 9)
  exact ⟨((d.neg.mul t).mul h.den.val).mul w.val,(y.mul h.modulus).mul w.val⟩

theorem key (c : Chart E C') :
    let k := fun x ↦ Box.key (n x) (s' x) (m' x) (C' x)
    V E (fun x ↦ (k x).1) ∧ V E (fun x ↦ (k x).2) := by
  have y := h.axis c.a c.j c.A
  exact ⟨h.toGrid.snap (h.axis c.origin.re c.origin.im (Num.const 1)) y,
    h.toGrid.snap (h.axis c.b c.k c.B) y⟩

end Rational
end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
