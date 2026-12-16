import FastPrepGenerator
import FastLeafExp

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


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


open Seeds (steps seedArg)
open LeafBank (expHalf)

theorem halfFits {u : Digits.Code} {z : ℂ}
    (h : Good u z) (hz : ‖z‖ ≤ 32) (hr : 0 ≤ z.re)
    (H : ℕ) (hi : i ≤ steps H) :
    Line.Fixed.fits (2*steps H+67)
      (Seeds.iterate (2^(2*steps H)) (LeafBank.initial u (steps H)) i) := by
  let k := steps H
  let a := LeafBank.initial u k
  let x := fun i ↦ unpack (2*k) (Seeds.iterate (2^(2*k)) a i)
  have hs : ‖x 0-(1+seedArg z k)‖ ≤ 3*stepSize (2*k) := by
    have hu : Good (Digits.add (num 1) (Digits.divide u (2^k))) (1+seedArg z k) := by
      simpa only [seedArg,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using
        (goodNum 1).plus (h.divideNat (show 0 < 2^k by positivity))
    exact (hu.accurate (2*k)).trans (by linarith [small (2*k)])
  have hu (j : ℕ) : ‖x (j+1)-x j*x j‖ ≤ stepSize (2*k) := by
    have he (D : ℤ) (v : VecZ) : Seeds.iterate D v (j+1) =
        shrink D (times (Seeds.iterate D v j) (Seeds.iterate D v j)) := by
      simp only [Seeds.iterate,Nat.fold_succ]
    simp only [x,he]
    rw [Line.ZTransform.shrinkEq (2*k) (2*k),timesEq]
    exact encodeBound _ _
  exact signedCap (B := 2*k) (c := 65) (Seeds.expIntermediate x hz hr hs hu hi)
    (by unfold k; omega)

theorem Generator.half (hu : Generator W u') (h : ∀ x, Good (u' x) (z x))
    (hz : ∀ x, ‖z x‖ ≤ 32) (hr : ∀ x, 0 ≤ (z x).re) :
    Generator W (fun x ↦ expHalf (u' x)) := by
  refine ⟨Num.const (2^64),?_⟩
  intro b hb
  have hk := Squares.steps hb
  have hn := shift (unitLog hk) (unitScale hk)
  have hh := (Generator.num (Num.const 1)).add (hu.divide hn)
  have ha := hh.eval _ (Squares.twice hk)
  exact Squares.rounded hb ha (fun x _ hi ↦ halfFits (h x) (hz x) (hr x) _ hi)

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
