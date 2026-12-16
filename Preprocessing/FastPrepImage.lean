import FastPrepSequence

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

namespace Image
variable {xs ys : List ℤ} {V : Image} {x : ℤ}

def fill (V : Image) (k : ℕ) : List ℤ → Image
  | [] => V
  | y :: ys => fill (Function.update V k y) (k+1) ys

theorem single (V : Image) (k : ℕ) (y : ℤ) :
    V.fill k [y] = Function.update V k y := rfl

theorem outside (V : Image) (k : ℕ) (xs : List ℤ) (h : i < k ∨ k+xs.length ≤ i) :
    V.fill k xs i = V i := by
  induction xs generalizing k V with
  | nil => rfl
  | cons y ys ih =>
    rw [List.length_cons] at h
    rw [fill,ih _ _ (by omega),Function.update_of_ne (by omega : i ≠ k)]

theorem inside (h : xs[i]? = some x) (V : Image) (k : ℕ) : V.fill k xs (k+i) = x := by
  induction xs generalizing i k V with
  | nil => simp at h
  | cons y ys ih =>
    rw [fill]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      rw [outside _ _ _ (by omega),Nat.add_zero,Function.update_self,h]
    | succ i =>
      rw [show k+(i+1) = k+1+i by omega]
      exact ih h _ _

theorem append (V : Image) (k : ℕ) (xs ys : List ℤ) :
    V.fill k (xs++ys) = (V.fill k xs).fill (k+xs.length) ys := by
  induction xs generalizing k V with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,fill,ih,fill,List.length_cons,show k+1+xs.length = k+(xs.length+1) by omega]

theorem patch (V : Image) (k : ℕ) (xs : List ℤ) (hi : i < k) (x : ℤ) :
    Function.update (V.fill k xs) i x = fill (Function.update V i x) k xs := by
  induction xs generalizing k V with
  | nil => rfl
  | cons y ys ih =>
    rw [fill,ih _ _ (by omega),fill,Function.update_comm (by omega : k ≠ i)]

theorem header (V : Image) (k : ℕ) (xs ys : List ℤ) :
    Function.update ((V.fill (k+1) xs).fill (k+1+xs.length) ys) k (xs.length:ℤ) =
      V.fill k (World.join xs ys) := by
  rw [← append,patch _ _ _ (by omega)]
  rfl

end Image
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
