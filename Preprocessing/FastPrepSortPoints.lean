import FastPrepEmitCases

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


namespace Sorting
open Line.Build
variable {slope flip : Bool}

theorem gridGet (xs : List α) (ys : List β) (hi : i < xs.length) (hj : j < ys.length) :
    (xs ×ˢ ys)[j+ys.length*i]? = some (xs[i],ys[j]) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.product_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.add_zero,
        List.getElem?_append_left (by simpa only [List.length_map] using hj),
        List.getElem?_map,List.getElem?_eq_getElem hj]
      rfl
    | succ i =>
      rw [Nat.mul_succ,← Nat.add_assoc,
        List.getElem?_append_right (by rw [List.length_map]; omega),
        List.length_map,Nat.add_sub_cancel]
      exact ih (Nat.lt_of_succ_lt_succ hi)

def point (b i : ℕ) : VecZ := ((i / (b+1):ℕ),(i % (b+1):ℕ))

theorem pointsLen (a b : ℕ) : (Catalogue.points a b).length = (a+1)*(b+1) := by
  simp only [Catalogue.points,List.length_product,List.length_map,List.length_range]

theorem pointsRead {a b : ℕ} (hi : i < (a+1)*(b+1)) :
    (Catalogue.points a b)[i]? = some (point b i) := by
  have hh : i/(b+1) < a+1 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos b)).mpr hi
  have ht := Nat.mod_lt i (Nat.succ_pos b)
  let r := fun j ↦ (List.range (j+1)).map (Nat.cast : ℕ → ℤ)
  have he (j : ℕ) : (r j).length = j+1 := by simp [r]
  have hu := gridGet (r a) (r b) (i := i/(b+1)) (j := i%(b+1))
    (by rw [he]; exact hh) (by rw [he]; exact ht)
  conv at hu => lhs; rw [he,Nat.mod_add_div]
  simp only [r,List.getElem_map,List.getElem_range] at hu
  exact hu

structure Job where
  a : ℕ
  b : ℕ
  u : VecZ

namespace Job

def src (J : Job) (slope : Bool) :=
  if slope then Direction.input J.a J.b else Catalogue.points J.a J.b

def len (J : Job) (slope : Bool) :=
  if slope then (J.b+1)*(2*J.a+2+1) else (J.a+1)*(J.b+1)

def atIndex (J : Job) (slope : Bool) (i : ℕ) : VecZ :=
  if slope then Direction.shift J.a (point (2*J.a+2) i) else point J.b i

theorem lenEq (J : Job) (slope : Bool) : (J.src slope).length = J.len slope := by
  cases slope <;> simp [src,len,Direction.input,pointsLen]

theorem positive (J : Job) (slope : Bool) : 0 < J.len slope := by
  unfold len
  split <;> positivity

theorem atEq {J : Job} (hi : i < J.len slope) :
    (J.src slope)[i]? = some (J.atIndex slope i) := by
  cases slope
  · exact pointsRead hi
  · rw [src,ite_eq_left rfl,Direction.input,List.getElem?_map,
      pointsRead (a := J.b) (b := 2*J.a+2) hi]
    rfl

end Job
end Sorting
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
