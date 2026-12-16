import FastPrepLiftPrior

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
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

namespace Copy
variable {d : α → ℕ}

def state (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) (x : α) (i : ℕ) :=
  Function.update ((X.data x).fill (n x+1) ((xs x).take i)) (n x) (i:ℤ)

theorem keep (X : Frame α) (xs : α → List ℤ) (h : i < n x) :
    state X n xs x j i = X.data x i := by
  rw [state,Function.update_of_ne h.ne,Image.outside _ _ _ (by omega)]

theorem cursor (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) (x : α) (i : ℕ) :
    state X n xs x i (n x) = i := Function.update_self ..

theorem part {ys : List ℤ} (hi : i < ys.length) :
    ys.take (i+1) = ys.take i ++ [ys[i]] := by
  induction ys generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hh : i < ys.length := Nat.lt_of_succ_lt_succ hi
      change y :: ys.take (i+1) = y :: (ys.take i ++ [ys[i]])
      rw [ih hh]

theorem next (X : Frame α) {xs : α → List ℤ} (n : α → ℕ) (hi : i < (xs x).length) :
    state X n xs x (i+1) = Function.update
      (Function.update (state X n xs x i) (n x+1+i) ((xs x)[i]'hi)) (n x) (i+1:ℕ) := by
  simp only [state,part hi,Image.append,Image.single,
    List.length_take,min_eq_left hi.le]
  rw [Function.update_comm (by omega : n x ≠ n x+1+i),Function.update_idem]

theorem finish (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) (x : α) (z : ℤ) :
    Function.update (state X n xs x (xs x).length) (n x) z =
      (X.data x).fill (n x) (z :: xs x) := by
  rw [state,List.take_length,Function.update_idem,Image.patch _ _ _ (by omega)]
  rfl

theorem earlier {Y : Frame β} (h : X.Address n)
    (hs : ∀ y, Y.N y = X.N (q y)) (hm : ∀ y, Y.space y = X.space (q y))
    (hu : ∀ y, ∀ i, i < n (q y) → Y.data y i = X.data (q y) i) :
    Extends Y.world (X.before n) q := by
  refine ⟨hs,?_⟩
  intro w m M y he
  obtain ⟨hy,rfl,hM⟩ := he
  have hx : X.Sound (q y) :=
    ⟨by rw [← hs]; exact hy.large,by rw [← hs,← hm]; exact hy.room⟩
  have hl := (h _ hx).2.le
  rw [← hm] at hl
  refine ⟨hx,hm y,hl,by rw [← hs]; exact hM.input,?_⟩
  intro i hi ht
  rw [← hs] at hi
  rw [hM.data _ hi (ht.trans_le hl),hu y i ht]

end Copy
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
