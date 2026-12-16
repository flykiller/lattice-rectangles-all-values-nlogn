import FastLedgerAxesRoute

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
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Axes
open Line.ZTransform
variable {d' e' r l b H A u v z : ℕ} {dir : Bool}

structure Tile (N d n : ℕ) : Prop where
  pos : 0 < N
  pitch : 0 < d
  width : 0 < n
  divides : d*n ∣ N

namespace Tile
variable (h : Tile N d' m)
include h

theorem size : (N/m)*m = N := Nat.div_mul_cancel (dvd_of_mul_left_dvd h.divides)

theorem rows : 0 < N/m := Nat.pos_of_mul_pos_right (h.size.symm ▸ h.pos)

theorem toCell (hr : r < N/m) (hi : i < m) : atRow d' m r i < N := by
  obtain ⟨u,he⟩ := h.divides
  have he' : N/m = u*d' := by
    rw [he,show d'*m*u=u*d'*m by ring,Nat.mul_div_cancel _ h.width]
  have hu : r/d' < u := (Nat.div_lt_iff_lt_mul h.pitch).mpr (hr.trans_eq he')
  exact (limitPoint (Nat.mod_lt r h.pitch) hi hu).trans_eq he.symm

theorem toRow (hi : i < N) : track d' m i < N/m := by
  obtain ⟨u,he⟩ := h.divides
  have he' : N/m = d'*u := by
    rw [he,show d'*m*u=d'*u*m by ring,Nat.mul_div_cancel _ h.width]
  have hu : i/d'/m < u := by
    rw [Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul (Nat.mul_pos h.pitch h.width),mul_comm u,← he]
    exact hi
  exact (low (Nat.mod_lt i h.pitch) hu).trans_eq he'.symm

theorem toColumn (i : ℕ) : place d' m i < m := Nat.mod_lt _ h.width

end Tile

theorem playPitch (dir : Bool) (H : ℕ) (ns : List ℕ) (R : Layer) :
    (play dir H R ns).pitch = R.pitch * ns.prod := by
  induction ns generalizing R with
  | nil => exact (Nat.mul_one _).symm
  | cons n ns ih =>
    change (play dir H (Layer.step dir H R n) ns).pitch = _
    rw [ih,List.prod_cons,← Nat.mul_assoc];rfl

theorem product (B : Task) : B.route.prod = B.span := by
  rw [Task.route,List.prod_reverse,Tensor.dimension];rfl

theorem tile {B : Task} (h : 0 < B.span) (hj : j < B.steps) (dir : Bool) :
    Tile B.span (B.layer dir j).pitch B.route[j] := by
  have he := List.prod_take_mul_prod_drop B.route j
  rw [List.drop_eq_getElem_cons (show j < B.route.length from hj),List.prod_cons,
    product,← Nat.mul_assoc] at he
  have hp := Nat.pos_of_mul_pos_right (he.symm ▸ h)
  rw [Task.layer,playPitch,Task.start,one_mul]
  exact ⟨h,Nat.pos_of_mul_pos_right hp,Nat.pos_of_mul_pos_left hp,⟨_,he.symm⟩⟩

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
