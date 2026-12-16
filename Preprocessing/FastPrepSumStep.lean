import FastPrepSumTools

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


namespace Pages
open Line.Build Cells.Setup.Frame
variable {δ : Type} {e : Codec γ} {y₀ : γ} {a' b' i' j' : α → ℕ}
variable {z : α → Build.Shape} {k' : α → Key} {u' : α → VecZ}
variable {b K L H M' : ℕ}

variable {s : Build.Shape} {u : VecZ} {flip : Bool}
attribute [local irreducible] Words.boxBits Words.boxSigned Catalogue.weights
  Direction.store Direction.table

namespace Sums
variable {xs : List VecZ} {y : VecZ} {f' : VecZ → VecZ}
variable {src : α → List VecZ} {term : α → VecZ → VecZ}

def row (f' : VecZ → VecZ) (xs : List VecZ) := (Words.scanZ f' xs 0).toArray

theorem asScan (f' : VecZ → VecZ) (xs : List VecZ) (y : VecZ) :
    Words.scanZ f' xs y = xs.scanl (fun s i ↦ s+f' i) y := by
  induction xs generalizing y with
  | nil => rfl
  | cons i xs ih => rw [Words.scanZ,List.scanl_cons,ih]

theorem size (f' : VecZ → VecZ) (xs : List VecZ) :
    (row f' xs).size = xs.length+1 := by
  rw [row,List.size_toArray,asScan,List.length_scanl]

theorem zero (f' : VecZ → VecZ) (xs : List VecZ) :
    (row f' xs).getD 0 0 = 0 := by
  cases xs <;> simp only [row,Words.scanZ,Array.getD_eq_getD_getElem?,List.getElem?_toArray,
    List.getElem?_cons_zero,Option.getD_some]

theorem next (f' : VecZ → VecZ) (hi : i < xs.length) :
    (row f' xs).getD (i+1) 0 = (row f' xs).getD i 0 + f' (Ranks.point xs i) := by
  have hh : i+1 < (row f' xs).size := by rw [size]; omega
  rw [getAt hh,getAt (Nat.lt_of_succ_lt hh),Ranks.pointEq hi]
  simp only [row,asScan,List.getElem_toArray,List.getElem_succ_scanl]

end Sums
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
