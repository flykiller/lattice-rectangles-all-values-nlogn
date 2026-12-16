import FastPrepHeadCode

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 128000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Charts
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' s' l' r' : α → ℕ}
variable {C' : α → ChartZ}
open Cells.Setup.Frame

variable {C : ChartZ} {D d l b : ℕ} {d' e' i' j' : α → ℕ}
open Transfer

namespace Head
open Line.Build Pages
variable {z : Build.Shape} {u : VecZ} {flip : Bool} {code : OrderCode} {z' : α → Build.Shape}
variable {u' : α → VecZ} {code' : α → OrderCode}
attribute [local irreducible] Words.boxBits Catalogue.weights Direction.table Direction.store

theorem normal (a : Z E f) (b : Z E g) : V E (fun x ↦ Box.normPair (f x) (g x)) :=
  V.select (b.equal (Z.const 0)) (V.const (0,1))
    (V.select (b.lt (Z.const 0)) (u := fun x ↦ (-(f x),-(g x))) (v := fun x ↦ (f x,g x))
      ⟨a.neg,b.neg⟩ ⟨a,b⟩)

theorem slope (a : Z E f) (b : Z E g) (u : V E u') :
    Flag E (fun x ↦ Box.leSlope (f x) (g x) (u' x)) :=
  let v := normal u.im u.re
  let w := normal b a
  Sorting.flagLe (v.re.mul w.im) (w.re.mul v.im)

theorem backwards (a : Z E f) (b : Z E g) :
    Flag E (fun x ↦ decide (f x < 0 ∨ (f x = 0 ∧ g x < 0))) := by
  have neg (g : α → ℤ) (a : Z E g) : Flag E (fun x ↦ decide (g x < 0)) :=
    (a.lt (Z.const 0)).eq (by intro; simp only [decide_eq_true_eq])
  have zero : Flag E (fun x ↦ decide (f x = 0)) :=
    (a.equal (Z.const 0)).eq (by intro; simp only [decide_eq_true_eq])
  apply Z.eq (Sorting.flagOr (neg f a) (Sorting.flagAnd zero (neg g b)))
  intro x
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]

theorem size (C : ChartZ) :
    (directionsFor C).size = (2^(shape C).2+1)*(2*2^(shape C).1+3) := by
  rw [directionsFor,Direction.table,List.size_toArray,Direction.slopes,List.length_mergeSort,
    List.length_map,Sorting.pointsLen]

end Head
end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
