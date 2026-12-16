import FastPrepWriterFinite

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

theorem listTotal {f' : Fin k → γ} {r' : Fin k → ℕ} (h : ∀ i, (e.pack (f' i)).length = r' i) :
    ((List.ofFn f').flatMap e.pack).length = ∑ i, r' i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.flatMap_cons,List.length_append,Fin.sum_univ_succ,h]
    exact congrArg (r' 0 + ·) (ih (f' := fun i ↦ f' i.succ)
      (r' := fun i ↦ r' i.succ) (fun i ↦ h i.succ))

theorem finiteLength {f' : Fin k → γ} {r' : Fin k → ℕ}
    (h : ∀ i, (e.pack (f' i)).length = r' i) :
    (e.arrayWords (Array.ofFn f')).length = k+(∑ i, r' i)+1 := by
  rw [Codec.arrayLength,Array.size_ofFn,Codec.contents,Array.toList_ofFn,listTotal h]

theorem finiteNum {r' : α → Fin k → ℕ} (h : ∀ i, Num W.env (fun x ↦ r' x i)) :
    Num W.env (fun x ↦ k+(∑ i, r' x i)+1) := by
  have hv := Num.sum (u := r') h
  exact (((Num.const k).add hv).add (Num.const 1)).eq (by intro; rw [List.sum_ofFn])

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
