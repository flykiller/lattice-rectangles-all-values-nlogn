import FastPrepLiftProgram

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

variable {δ : Type} {d : Codec δ} {a' : α → γ} {b' : α → δ} {deflt : γ}

namespace Buffer
variable {zs : α → List ℤ} {b : α → ℕ} {l : ℕ}

theorem replaceFirst (V : Image) (k : ℕ) (u v : ℤ) (xs : List ℤ) :
    Function.update (V.fill k (u :: xs)) k v = V.fill k (v :: xs) := by
  rw [Image.fill,Image.patch _ _ _ (by omega),Function.update_idem,Image.fill]

theorem replaceAfter (V : Image) (k : ℕ) (u v : ℤ) (xs ys : List ℤ) :
    Function.update (V.fill k (xs ++ (u :: ys))) (k+xs.length) v =
    V.fill k (xs ++ (v :: ys)) := by
  rw [Image.append,replaceFirst,Image.append]

theorem overwrite (V : Image) (k : ℕ) (xs ys : List ℤ) (h : xs.length = ys.length) :
    (V.fill k xs).fill k ys = V.fill k ys := by
  funext i
  by_cases hi : i < k ∨ k+ys.length ≤ i
  · rw [Image.outside _ _ _ hi,Image.outside _ _ _ (by omega),Image.outside _ _ _ hi]
  · have hh : i-k < ys.length := by omega
    obtain ⟨j, rfl⟩ : ∃ j, i = k+j := ⟨i-k,by omega⟩
    have hu : j < ys.length := by omega
    rw [Image.inside (List.getElem?_eq_getElem hu),Image.inside (List.getElem?_eq_getElem hu)]

theorem overwriteAfter (V : Image) (k : ℕ) (xs ys zs : List ℤ) (h : ys.length = zs.length) :
    (V.fill k (xs ++ ys)).fill (k+xs.length) zs = V.fill k (xs ++ zs) := by
  rw [Image.append,overwrite _ _ _ _ h,Image.append]

def pad (k v : ℕ) : List ℤ := (v:ℤ) :: List.replicate k 0

theorem padLen (k v : ℕ) : (pad k v).length = k+1 := by simp [pad]

theorem zeros (W : World α) (k : ℕ) : Fields W (fun _ ↦ List.replicate k 0) := by
  induction k with
  | zero => exact Fields.nil
  | succ k ih =>
    simp only [List.replicate_succ]
    exact .cons (Z.const 0) ih

theorem padded (h : Num W.env b) (k : ℕ) : Fields W (fun x ↦ pad k (b x)) :=
  .cons h.val (zeros W k)

end Buffer
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
