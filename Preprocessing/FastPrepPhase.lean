import FastPrepHalf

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


theorem commonPi (h : Shift (env W) n) :
    Z (env W) (fun x ↦ Seeds.common (n x)) := by
  have t := (Squares.steps h).add (Shift.const 10)
  exact piInteger (unitLog t) (unitScale t)

theorem linearDigit (h : Shift (env W) n) (hp : Z (env W) f)
    (hc : Z (env W) g) (hd : Num (env W) d) :
    Z (env W) (fun x ↦ Seeds.linearDigit (n x) (f x) (g x) (d x)) := by
  have t := Squares.twice (h.add (Shift.const 10))
  exact ((hp.mul hc).mul h.val).div (t.val.mul hd.val)

theorem initialValue (h : Shift (env W) n) (b : Bool)
    (hc : Z (env W) g) (hd : Num (env W) d) :
    V (env W) (fun x ↦ Seeds.start (n x) (Seeds.common (n x)) b (g x) (d x)) := by
  have t := (Squares.twice (Squares.steps h)).val
  have v := linearDigit (Squares.steps h) (commonPi h) hc hd
  cases b
  · exact ⟨t.add v,Z.const 0⟩
  · exact ⟨t,v⟩

theorem digit (h : Shift (env W) n) (b : Bool) (hc : Z (env W) g)
    (hd : Num (env W) d) (hp : ∀ x, 0 < d x)
    (hb : ∀ x, |g x| ≤ 6*(d x:ℤ)) (hr : ∀ x, 0 ≤ (Seeds.argument b (g x) (d x)).re) :
    V (env W) (fun x ↦ Seeds.digit (n x) (Seeds.common (n x)) b (g x) (d x)) :=
  Squares.rounded h (initialValue h b hc hd)
    (fun x ↦ Seeds.runBound (n x) (hp x) (hb x) (hr x))

theorem phase (hd : Num (env W) d) (hi : Num (env W) p) (hp : ∀ x, 0 < d x) :
    Generator W (fun x ↦ Digits.phase (d x) (p x)) := by
  refine ⟨Num.const 1,?_⟩
  intro l hl
  have t := (Z.const 2).mul (hi.mod hd).val
  apply digit hl true t hd hp _ (fun _ ↦ le_rfl)
  intro x
  have hh : ((p x % d x : ℕ):ℤ) < (d x:ℤ) := by exact_mod_cast Nat.mod_lt _ (hp x)
  rw [abs_of_nonneg (by positivity)]
  omega

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
