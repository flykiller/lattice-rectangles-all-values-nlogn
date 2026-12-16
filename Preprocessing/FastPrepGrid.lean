import FastPrepRootRead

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

namespace Scale
variable {W : World α}


theorem precisionAt (h : Num W.env W.N) :
    Num W.env (fun x ↦ precision (W.N x)) := ceilLog (h.add (Num.const 2))

theorem denominator (h : Num W.env W.N) :
    Num W.env (fun x ↦ Level.denominator (W.N x)) :=
  nextPower (((((Num.const 3).mul h).add (Num.const 1)).div (Num.const 2)).add (Num.const 1))

theorem fraction (h : Num W.env W.N) (i j : ℕ) :
    Num W.env (fun x ↦ 2^((precision (W.N x)+i)/j)) := by
  apply shift (((precisionAt h).add (Num.const i)).div (Num.const j))
  refine ⟨1+i,?_⟩
  intro x _
  rw [Nat.add_mul,Nat.one_mul]
  exact (Nat.div_le_self _ _).trans (Nat.add_le_add_left
    (Nat.le_mul_of_pos_right _ (precisionPos _)) _)

theorem radius (h : Num W.env W.N) :
    Num W.env (fun x ↦ Short.radius (W.N x)) := fraction h 9 10

theorem factor (h : Num W.env W.N) :
    Num W.env (fun x ↦ World.Codec.factor (W.N x)) := fraction h 0 60

theorem width (r : Num W.env (fun x ↦ (W.N x).sqrt)) (i : ℕ) :
    Num W.env (fun x ↦ Level.width (W.N x) i) := by
  apply shift (((Num.const i).mul (ceilLog r)).div (Num.const 5))
  obtain ⟨D,d⟩ := costOfLog r
  refine ⟨i*D,?_⟩
  intro x hx
  rw [Nat.mul_assoc]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (d x hx))

theorem fine (h : Num W.env W.N) : Z W.env (fun x ↦ 2^Box.bits (W.N x)) := by
  have hh := ((Num.const (2^12)).mul ((radius h).pow 2)).mul (factor h)
  apply hh.val.eq
  intro x
  simp only [Box.bits,Short.radius,World.Codec.factor,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,pow_add,← pow_mul]
  rw [Nat.mul_comm _ 2]

theorem sizes (h : Num W.env W.N) (r : Num W.env (fun x ↦ (W.N x).sqrt))
    (s : Num W.env p) : World.Codec.Sizes W W.N p :=
  ⟨⟨s,precisionAt h,r,denominator h,radius h,width r 2,fine h⟩,
    width r 3,width r 4,factor h⟩

end Scale
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
