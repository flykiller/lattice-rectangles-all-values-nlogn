import FastCookNodes

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Safe WindowDigits
namespace Weights
variable {b : ℕ → ℕ} {B I J : α → ℕ} {H : ℕ}

variable {ι : Type} {E : α → ι → ℤ} {u v : α → ℤ}

theorem zmax (a : Z E u) (b : Z E v) : Z E (fun x ↦ max (u x) (v x)) := by
  apply (Z.select (a.lt b) b a).eq
  intro x
  split
  · next h => exact (max_eq_right h.le).symm
  · next h => exact (max_eq_left (le_of_not_gt h)).symm

theorem zmin (a : Z E u) (b : Z E v) : Z E (fun x ↦ min (u x) (v x)) := by
  apply (Z.select (a.lt b) a b).eq
  intro x
  split
  · next h => exact (min_eq_left h.le).symm
  · next h => exact (min_eq_right (le_of_not_gt h)).symm

theorem width (h : Cook.Inputs W) : Num W.env (fun x ↦ widthNum (W.N x)) := by
  have v := ((Num.const 16).mul h.root)
  have w := (Num.const 32).mul ((Num.const 82).max
    ((Num.const 18).add (((Num.const 8).mul h.digits).div (Num.const 7))))
  apply v.min
  apply (Num.select (h.root.val.lt w.val) v w).eq
  intro x
  change (if (((W.N x).sqrt:ℤ) < ((32*spanP (W.N x):ℕ):ℤ)) then 16*(W.N x).sqrt else 32*spanP (W.N x)) = _
  simp only [Int.ofNat_lt]
  split
  · next h => rw [ite_eq_right (not_le_of_gt h)]
  · next h => rw [ite_eq_left (le_of_not_gt h)]

theorem sineAt (h : Cook.Inputs W) (hb : Shift (env W) B) :
    Z (env W) (fun x ↦ WindowDigits.sine (W.N x) (B x)) := by
  have hc := (Z.const 15).mul (number (width h)).val
  have hd := (Num.const 512).mul (number h.root)
  have H := SeriesWork.digit hb true hc hd
  apply zmax (Z.const 0)
  apply (H _ _ (fun _ => le_rfl)).im
  · intro x
    have := h.large x
    exact Nat.mul_pos (by decide) (Nat.sqrt_pos.mpr (by omega))
  · intro x
    have hu : widthNum (W.N x) ≤ 16 * (W.N x).sqrt := min_le_left _ _
    rw [abs_of_nonneg (by positivity)]
    omega

end Weights
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
