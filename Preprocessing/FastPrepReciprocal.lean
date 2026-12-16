import FastPrepRoundInverse

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 190000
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

def value (l N d : ℕ) (u : PairZ) :=
  let b := CyclicRow.bits l d (Digits.mul (Digits.num (CyclicRow.factor l N ^ 2)) (CyclicRow.mag u))
  Parts.dyadic b (Rounding.inverse l d b u)

theorem valueEq {a : PairZ} {z : ℂ} {d : ℕ} (hn : 0 < l) (hd : 0 < d)
    (hu : CyclicRow.Rep l d a z) (hz : 1/16 ≤ ‖z‖) (N : ℕ) :
    value l N d a = CyclicRow.reciprocal l N d a := by
  simp only [value,CyclicRow.reciprocal,Rounding.matchInverse hn hd hu hz]

theorem computable (hn : Num W.env W.N) (ha : Pair W a') (hd : Num (env W) d)
    (hp : ∀ x, 0 < d x) (h : 0 < l) (hu : ∀ x, CyclicRow.Rep l (d x) (a' x) (z x)) :
    F (env W) (fun x ↦ value l (W.N x) (d x) (a' x)) := by
  have t := (Generator.num ((factor hn l).pow 2)).mul ha.mag
  have b := bitUnit t hd h (fun x ↦ ⟨_,(CyclicRow.natural l _).times (hu x).magEq⟩) hp
  exact F.ratio (Rounding.components ha hd b l) b.val (Num.const 1)

theorem first (hn : Num W.env W.N) (ha : Pair W a') (hd : Num (env W) d)
    (hp : ∀ x, 0 < d x) (h : 0 < l) (hu : ∀ x, CyclicRow.Rep l (d x) (a' x) (z x)) :
    F (env W) (fun x ↦ CyclicRow.item l (W.N x) (d x) 1 (a' x)) := by
  apply (F.select (ha.test hd l) (computable hn ha hd hp h hu) (F.const (Parts.integer 0))).eq
  intro x
  rw [CyclicRow.item,ite_eq_left rfl]
  split
  · rename_i ht
    have hg := (CyclicRow.keepEq h (hp x) (hu x)).mp ht
    exact valueEq h (hp x) (hu x) (by linarith only [hg]) _
  · rfl

theorem second (hn : Num W.env W.N) (ha : Pair W a') (hd : Num (env W) d)
    (hp : ∀ x, 0 < d x) (h : 0 < l) (hu : ∀ x, CyclicRow.Rep l (d x) (a' x) (z x)) :
    F (env W) (fun x ↦ CyclicRow.item l (W.N x) (d x) 2 (a' x)) := by
  have hj := computable hn ha.square (hd.pow 2) (fun x ↦ pow_pos (hp x) _) h
    (fun x ↦ (hu x).squareEq)
  apply (F.select (ha.test hd l) hj (F.const (Parts.integer 0))).eq
  intro x
  rw [CyclicRow.item,ite_eq_right (by decide : (2:ℕ) ≠ 1)]
  split
  · rename_i ht
    have hg := (CyclicRow.keepEq h (hp x) (hu x)).mp ht
    exact valueEq h (pow_pos (hp x) _) (hu x).squareEq
      (by rw [norm_pow]; nlinarith only [hg]) _
  · rfl
end Algebraic
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
