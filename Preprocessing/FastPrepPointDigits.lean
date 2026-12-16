import FastPrepStride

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


namespace Points
variable {d : α → ℕ}
open Seeds (steps)

open Line.ZTransform

theorem digits (hn : Num W.env W.N) (hr : Num W.env (fun x ↦ (W.N x).sqrt)) :
    Num W.env (fun x ↦ RootBank.prec (W.N x)) := by
  have b := ((Scale.coeff hn).add (Num.const 7)).add (Scale.extraOf (hr.add (Num.const 1)))
  have q := (Num.const 2).mul hn
  have a := Scale.extraOf ((((Num.const 1).mul q).add q).add (Num.const 1))
  have c := Scale.extraOf (((Num.const 1).add q).add (Num.const 1))
  have e := Scale.extraOf (((Num.const 2).mul q).mul q)
  exact (((((b.add a).add c).add e).add (Num.const 3)).add (Num.const 2)).add (Num.const (extra 3))

theorem unit (hn : Num W.env W.N) (hr : Num W.env (fun x ↦ (W.N x).sqrt)) :
    Shift (env W) (fun x ↦ RootBank.prec (W.N x)) := by
  have hl : BSize.Linear RootBank.prec := by
    refine ⟨256,fun N h ↦ ?_⟩
    exact (Nat.le_add_right _ _).trans (RootBank.limit h)
  exact scalar (Scale.unitOfLinear (digits hn hr) hl).val

theorem fits (H : ℕ) (ha : a < m) (hi : i ≤ steps H) :
    Line.Fixed.fits (2*steps H+67)
      (Seeds.iterate (2^(2*steps H)) (Radial.first H a m) i) := by
  have he : ‖Radial.x H a m i‖ ≤ 2^1 := by rw [pow_one]; exact (Radial.error H ha hi).2
  exact signedCap (B := 2*steps H) (c := 1) (v := Radial.raw H a m i) he (by omega)

theorem radial (h : Shift (env W) n) (ha : Num (env W) p) (hd : Num (env W) d)
    (ht : ∀ x, p x < d x) :
    V (env W) (fun x ↦ Radial.value (n x) (p x) (d x)) := by
  have b := Squares.steps h
  have t := linearDigit b (commonPi h) ((Z.const 2).mul ha.val) hd
  have hu : V (env W) (fun x ↦ Radial.first (n x) (p x) (d x)) :=
    ⟨(Squares.twice b).val.sub t,Z.const 0⟩
  exact Squares.rounded h hu (fun x _ hi ↦ fits _ (ht x) hi)

end Points
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
