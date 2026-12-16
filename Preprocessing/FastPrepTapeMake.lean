import FastPrepTapeBound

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


namespace Tapes
open Cells.Setup.Frame
variable {d e : Codec ℕ} {a' : Codec γ} {f' : ℕ → γ}

def Makes (W : World α) (e : Codec ℕ) :=
  Emits W (fun x ↦ e.pack (W.N x)) (fun x ↦ W.N x*precision (W.N x))

theorem Makes.extend (h : Makes W e) (v : Extends U W q) : Makes U e := by
  unfold Makes
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size]
  exact Emits.extend h v

theorem Makes.join (h : Makes W d) (m : Measured d)
    (step : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q → Present U d → Makes U e) :
    Makes W (d.both e) := by
  let t := fun x ↦ W.N x*precision (W.N x)
  apply Emits.rescale (t := fun x ↦ t x+t x+1) _ 3
  · intro x hn
    have := Nat.le_mul_of_pos_right (W.N x) (precisionPos (W.N x))
    unfold t
    omega
  · apply Emits.joinPacked (e := d) (a' := W.N) (r := t)
      (ys := fun x ↦ e.pack (W.N x)) h m
    intro β U q v a
    have g := step v (a.eq (fun y ↦ (v.size y).symm))
    unfold Makes at g
    rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at g
    exact g

theorem Makes.both (h : Makes W d) (m : Measured d) (a : Makes W e) : Makes W (d.both e) :=
  h.join m (fun v _ ↦ a.extend v)

theorem Makes.onLarge (h : Makes (big W) e) : Makes W e := Emits.onLarge h

theorem Makes.ofLinear (h : Emits W (fun x ↦ e.pack (W.N x)) (fun x ↦ k*W.N x)) :
    Makes W e :=
  h.rescale k (fun _ _ ↦ Nat.mul_le_mul_left k (Nat.le_mul_of_pos_right _ (precisionPos _)))

theorem Makes.ofNext (h : Emits W (fun x ↦ e.pack (W.N x))
    (fun x ↦ k*(W.N x+1)*precision (W.N x))) : Makes W e := by
  apply h.rescale (k*2)
  intro x hn
  rw [← Nat.mul_assoc (k*2) _ _]
  exact Nat.mul_le_mul_right _ (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))

end Tapes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
