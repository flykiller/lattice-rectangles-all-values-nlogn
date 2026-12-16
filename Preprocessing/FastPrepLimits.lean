import FastPrepIterate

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


theorem scaleAdd (h : Scale.Sized W n) (j : ℕ) : Scale.Sized W (fun x ↦ n x+j) := by
  obtain ⟨B,h⟩ := h
  refine ⟨B+j,fun x hx ↦ ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (h x hx) (Nat.le_mul_of_pos_right _ (precisionPos _))

theorem scaleMul (h : Scale.Sized W n) (j : ℕ) : Scale.Sized W (fun x ↦ j*n x) := by
  obtain ⟨B,h⟩ := h
  refine ⟨j*B,fun x hx ↦ ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (h x hx)

theorem shiftUnit (h : Num (env W) n) (hs : Scale.Sized W n) :
    Shift (env W) n :=
  (shift h hs).val.eq (by intro; simp only [Nat.cast_pow,Nat.cast_ofNat])

theorem unitScale (h : Shift (env W) n) : Scale.Sized W n := by
  obtain ⟨D,d⟩ := (realize h.val).narrow
  refine ⟨D,?_⟩
  intro x hx
  have hh : |(2:ℤ)^n x| ≤ 2^(D*precision (W.N x)) := d x hx
  rw [abs_of_nonneg (by positivity)] at hh
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp hh

theorem unitLog (h : Shift (env W) n) : Num (env W) n := by
  have hn : Num (env W) (fun x ↦ 2^n x) :=
    h.val.eq (by intro; simp only [Nat.cast_pow,Nat.cast_ofNat])
  exact (clog hn).eq (fun x ↦ Nat.clog_pow _ _ (by decide))

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
