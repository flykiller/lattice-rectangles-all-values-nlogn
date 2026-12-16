import FastPrepPacked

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

theorem Packed.axis {f' : α → ℤ → γ}
    (h : Packed W (e.array deflt) (fun x ↦ axisStore (n x) (f' x)))
    (hn : Num W.env n) (hp : Z W.env f) (hi : ∀ x, f x ∈ axisZ (n x)) :
    Packed W e (fun x ↦ f' x (f x)) := by
  let idx := fun x ↦ (f x+n x).toNat
  have hh (x : α) : idx x < 2*n x+1 ∧ (idx x:ℤ)-n x = f x := by
    have hu := hi x
    rw [axisZ,Finset.mem_Icc] at hu
    unfold idx
    omega
  unfold axisStore at h
  apply (h.tab (hp.add hn.val).toNat (fun x ↦ (hh x).1)).eq
  intro x
  exact congrArg (f' x) (hh x).2

theorem Emits.install {a' : α → γ} (h : Emits (X.before n) (fun x ↦ e.pack (a' x)) t)
    (l : X.Located n (fun x ↦ (e.pack (a' x)).length))
    (b : Limited (X.before n) (fun x ↦ e.pack (a' x))) :
    X.Saves n (fun x ↦ e.pack (a' x)) t ∧
    Packed (X.written n (fun x ↦ e.pack (a' x))) e a' :=
  ⟨h.save l b,⟨_,l.writtenSpan b.widths⟩⟩

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
