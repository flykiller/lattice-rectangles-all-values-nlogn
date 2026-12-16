import FastPrepRankInput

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

theorem Limited.items (h : Limited W (fun x ↦ e.arrayWords (A x))) :
    SmallItems W e A := by
  obtain ⟨D,d⟩ := h.widths
  refine ⟨D,?_⟩
  intro x hx i hi z hz
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hz
  exact d x hx _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_of_getElem? (e.contentsGet _ hi hj))))

theorem Limited.ofFn {g : α → Fin k → γ}
    (h : Limited W (fun x ↦ e.arrayWords (Array.ofFn (g x)))) (i : Fin k) :
    Limited W (fun x ↦ e.pack (g x i)) := by
  have t := h.get (n := fun _ ↦ i.val) (by intro; rw [Array.size_ofFn]; exact i.isLt)
  simpa only [Array.getElem_ofFn] using t

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
