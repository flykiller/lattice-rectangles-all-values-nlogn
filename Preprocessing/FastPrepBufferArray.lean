import FastPrepBufferLoop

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

theorem Fold.array (h : Fold e u' k) (v : γ) :
    Fold (e.array v) (Online.cap u') (k+2) := by
  refine ⟨fun g ↦ h.narrowCap g,?_⟩
  intro α W A s
  refine ⟨(Num.const _).eq (fun x ↦ (padLen ..).symm),?_⟩
  intro β Y q p t l
  exact save h (s.extend t) (by simpa only [padLen] using l)

theorem Fold.plane (h : Fold e u' k) (v : γ) :
    Fold (e.plane v) (Online.square u') (k+2+2) :=
  (h.array v).array #[]

end Buffer
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
