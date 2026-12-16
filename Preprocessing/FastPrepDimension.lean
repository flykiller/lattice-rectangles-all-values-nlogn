import FastPrepCubeStep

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

variable {f' : α → ℕ → ℕ → γ} {s' c' r' : ℕ → ℕ}

def arrLen (a k : ℕ) := a + a*k + 1
def arrTime (a t : ℕ) := (t+3)*a+1

theorem arrLenNum (h : Num W.env n) (k : Num W.env r) :
    Num W.env (fun x ↦ arrLen (n x) (r x)) :=
  (h.add (h.mul k)).add (Num.const 1)

theorem tabLength {f : ℕ → γ} (n : ℕ) (h : ∀ i, (e.pack (f i)).length = k) :
    (e.arrayWords (Array.ofFn (fun j : Fin n ↦ f j.val))).length = arrLen n k := by
  rw [(UniformWidth.ofFn (f := fun j : Fin n ↦ f j.val) (e := e) (fun j ↦ h j.val)).length,
    Array.size_ofFn,arrLen]

theorem Writer.bySize (hl : ∀ x N i, (e.pack (f' x N i)).length = r' N)
    (hr : Num W.env (fun x ↦ r' (W.N x))) (hs : Num W.env (fun x ↦ s' (W.N x)))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < s' (U.N y)) →
      Writer U (fun y ↦ e.pack (f' (q y) (U.N y) (i y))) (fun y ↦ c' (U.N y))) :
    Writer W (fun x ↦ e.arrayWords
        (Array.ofFn (fun i : Fin (s' (W.N x)) ↦ f' x (W.N x) i.val)))
      (fun x ↦ arrTime (s' (W.N x)) (c' (W.N x))) := by
  apply Writer.tabulate (f' := fun x j ↦ f' x (W.N x) j.val) (e := e)
    (t := fun x ↦ c' (W.N x)) (fun x j ↦ hl x _ _) hr hs
  intro β U q i v hi ht
  have hh := step v hi (fun y ↦ by rw [v.size]; exact ht y)
  refine (hh.eq ?_).bound ?_
  · intro y
    rw [v.size]
  · intro y _
    rw [v.size]
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
