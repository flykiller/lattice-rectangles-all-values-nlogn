import FastPrepSquares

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


namespace Squares
open Line.ZTransform
variable {z : α → VecZ}


def Bounded (n : α → ℕ) (z : α → VecZ) :=
  ∀ x, ∀ i ≤ n x, Line.Fixed.fits (2*n x+67) (Seeds.iterate (2^(2*n x)) (z x) i)

theorem result (h : Shift (env W) n) (hv : V (env W) z) (hp : Bounded n z) :
    V (env W) (fun x ↦ Seeds.iterate (2^(2*n x)) (z x) (n x)) := by
  obtain ⟨D,t⟩ := scaleAdd (scaleMul (unitScale h) 2) 67
  have r := SeriesWork.iterate (S := row n z) (unitScale h) (fun _ _ ↦ rfl)
    ⟨D,fun x hx i hi j ↦ (loopSize (hp x i hi) j).up (t x hx)⟩
      (start h hv) (next n z)
  exact ⟨r 2,r 3⟩

theorem steps (h : Shift (env W) n) : Shift (env W) (fun x ↦ Seeds.steps (n x)) := by
  have hv := h.add (Shift.const 80)
  exact (hv.add (hv.add hv)).val.eq (by
    intro x
    simp only [Seeds.steps,show ∀ m : ℕ, 3*m = m+(m+m) by intro; omega])

theorem twice (h : Shift (env W) n) : Shift (env W) (fun x ↦ 2*n x) :=
  (h.add h).val.eq (fun _ ↦ by simp only [two_mul])

theorem rounded (h : Shift (env W) n) (hv : V (env W) z)
    (hp : Bounded (fun x ↦ Seeds.steps (n x)) z) :
    V (env W) (fun x ↦
      let k := Seeds.steps (n x)
      shrink (2^(2*k-n x)) (Seeds.iterate (2^(2*k)) (z x) k)) :=
  (result (steps h) hv hp).shrink ((twice (steps h)).sub h).val

end Squares
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
