import FastPrepLeafProgram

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

variable {f' : α → ℕ → ℤ → γ} {s' c' r' : ℕ → ℕ}

def axisCount (m : ℕ) := 2*m+1

theorem axisNum (h : Num W.env n) : Num W.env (fun x ↦ axisCount (n x)) :=
  ((Num.const 2).mul h).add (Num.const 1)

theorem axisLength {f : ℤ → γ} (r : ℕ) (h : ∀ i, (e.pack (f i)).length = k) :
    (e.arrayWords (axisStore r f)).length = arrLen (axisCount r) k :=
  tabLength (f := fun i ↦ f ((i:ℤ)-r)) _ (fun _ ↦ h _)

theorem Writer.axis (hl : ∀ x N i, (e.pack (f' x N i)).length = r' N)
    (hr : Num W.env (fun x ↦ r' (W.N x))) (hs : Num W.env (fun x ↦ s' (W.N x)))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℤ}, Extends U W q →
      Z U.env i → (∀ y, i y ∈ axisZ (s' (U.N y))) →
      Writer U (fun y ↦ e.pack (f' (q y) (U.N y) (i y))) (fun y ↦ c' (U.N y))) :
    Writer W (fun x ↦ e.arrayWords (axisStore (s' (W.N x)) (f' x (W.N x))))
      (fun x ↦ arrTime (axisCount (s' (W.N x))) (c' (W.N x))) := by
  apply Writer.bySize (e := e) (f' := fun x N i ↦ f' x N ((i:ℤ)-s' N))
    (s' := fun N ↦ axisCount (s' N)) (c' := c') (fun x N i ↦ hl x N _) hr (axisNum hs)
  intro β U q i v hi ht
  have hh : Num U.env (fun y ↦ s' (U.N y)) := (v.number hs).eq
    (fun y ↦ congrArg s' (v.size y).symm)
  apply step v (hi.val.sub hh.val)
  intro y
  have h : i y < 2*s' (U.N y)+1 := ht y
  rw [axisZ,Finset.mem_Icc]
  constructor <;> omega
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
