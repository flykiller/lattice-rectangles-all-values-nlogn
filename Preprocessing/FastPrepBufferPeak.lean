import FastPrepBufferWidth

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

variable {b' : α → ℕ} {u' : γ → ℕ} {v' : δ → ℕ}

def peak (f : γ → ℕ) (B : Array γ) (i : ℕ) :=
  (B.toList.take i).foldl (fun u x ↦ max u (f x)) 0

theorem peakZero (f : γ → ℕ) (B : Array γ) : peak f B 0 = 0 := rfl

theorem peakNext (f : γ → ℕ) {B : Array γ} (hi : i < B.size) :
    peak f B (i+1) = max (peak f B i) (f B[i]) := by
  have ht : i < B.toList.length := by simpa only [Array.length_toList]
  have step : B.toList.take (i+1) = B.toList.take i ++ [B[i]] := by
    conv => lhs; rw [← List.take_append_drop i B.toList]
    rw [List.drop_eq_getElem_cons ht,List.take_append,List.length_take,
      min_eq_left ht.le,List.take_take,min_eq_right (Nat.le_succ i),Array.getElem_toList]
    simp
  rw [peak,step,List.foldl_append]
  rfl

theorem peakEnd (f : γ → ℕ) (B : Array γ) : peak f B B.size = Online.cap f B := by
  rw [peak,List.take_of_length_le (by simp)]
  rfl

theorem peakSmall (f : γ → ℕ) (ys : List γ)
    (h : ∀ y ∈ ys, Width.Small l (f y : ℤ)) {v : ℕ} (a : Width.Small l (v : ℤ)) :
    Width.Small l (ys.foldl (fun u x ↦ max u (f x)) v : ℕ) := by
  induction ys generalizing v with
  | nil => exact a
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply ih (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))
    rcases le_total v (f y) with hy|hy
    · rw [max_eq_right hy]; exact h y (by simp)
    · rw [max_eq_left hy]; exact a

theorem Fold.narrowPeak (h : Fold e u' k) (s : Packed W (e.array deflt) A)
    (q : β → α) (i : β → ℕ) :
    ShortNat (W.pull q) (fun y ↦ peak u' (A (q y)) (i y)) := by
  obtain ⟨D,g⟩ := h.items s
  refine ⟨D,fun y hy ↦ ?_⟩
  apply peakSmall _ _ (fun z hz ↦ g (q y) hy z (List.mem_of_mem_take hz))
  simp [Width.Small]

theorem Fold.narrowCap (h : Fold e u' k) (s : Packed W (e.array deflt) A) :
    ShortNat W (fun x ↦ Online.cap u' (A x)) := by
  have a := h.narrowPeak s id (fun x ↦ (A x).size)
  simp only [id_eq,peakEnd] at a
  exact a

end Buffer
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
