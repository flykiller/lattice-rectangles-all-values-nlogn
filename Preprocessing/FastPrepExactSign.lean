import FastPrepPowerProgram

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 150000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


namespace Algebraic
open Nodal (orders)
variable {l : ℕ} {u v : Digits.Code} {x' y' : ℝ} {a' : α → PairZ}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

theorem scale (hn : Num (env W) n) (k : ℕ) :
    Shift (env W) (fun x ↦ Nat.clog 2 (n x)*k) := by
  apply shiftUnit ((clog hn).mul (Num.const k))
  obtain ⟨C,c⟩ := sizedLog hn
  refine ⟨k*C,?_⟩
  intro x hx
  dsimp only
  rw [Nat.mul_comm _ k,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (c x hx)

theorem depthUnit (h : Generator W u') (l : ℕ) :
    Shift (env W) (fun x ↦ CyclicRow.depth l (u' x)) :=
  scale (h.bound.add (Num.const 1)) (4*l)

theorem nonnegative (h : Generator W u') (l : ℕ) :
    Z (env W) (fun x ↦ if CyclicRow.nonneg l (u' x) = true then 1 else 0) := by
  have a := (h.eval _ (Shift.const 3)).re
  have b := (h.eval _ ((depthUnit h l).add (Shift.const 2))).re
  have p := (Z.const 1).lt a
  have q := a.lt (Z.const (-1))
  have r := b.lt (Z.const (-1))
  apply (Z.select p (Z.const 1) (Z.select q (Z.const 0)
    (Z.select r (Z.const 0) (Z.const 1)))).eq
  intro x
  simp only [CyclicRow.nonneg]
  split
  · simp
  split
  · simp
  simp only [decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

theorem le (h : Generator W u') (j : Generator W v') (l : ℕ) :
    Z (env W) (fun x ↦ if CyclicRow.leCode l (u' x) (v' x) = true then 1 else 0) :=
  nonnegative (j.sub h) l

theorem integer (h : Z (env W) f) : Generator W (fun x ↦ intCode (f x)) :=
  (Generator.num h.toNat).sub (Generator.num h.neg.toNat)

structure Pair (W : World α) (a : α → PairZ) : Prop where
  re : Generator W (fun x ↦ (a x).1)
  im : Generator W (fun x ↦ (a x).2)

theorem Pair.mag (h : Pair W a') : Generator W (fun x ↦ CyclicRow.mag (a' x)) :=
  (h.re.mul h.re).add (h.im.mul h.im)

theorem Pair.square (h : Pair W a') : Pair W (fun x ↦ CyclicRow.square (a' x)) :=
  ⟨(h.re.mul h.re).sub (h.im.mul h.im),(Generator.num (Num.const 2)).mul (h.re.mul h.im)⟩

theorem Pair.test (h : Pair W a') (hd : Num (env W) d) (l : ℕ) :
    Z (env W) (fun x ↦ if CyclicRow.keep l (d x) (a' x) = true then 1 else 0) :=
  le (Generator.num (hd.pow 2)) ((Generator.num (Num.const 16)).mul h.mag) l
end Algebraic
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
