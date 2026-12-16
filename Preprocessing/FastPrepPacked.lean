import FastPrepOrderRate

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

/-- A table and a computable base address. A later loop may choose the
    index using words written after the table. -/
def Packed (W : World α) (e : Codec γ) (v : α → γ) : Prop :=
  ∃ n, W.Span n (fun x ↦ e.pack (v x))

namespace Packed

theorem view (h : Packed W e a') : e.view W a' := by
  obtain ⟨_,g⟩ := h
  exact e.load g

theorem measure (h : Packed W e a') (m : Measured e) :
    Num W.env (fun x ↦ (e.pack (a' x)).length) := by
  obtain ⟨_,g⟩ := h
  exact m g

theorem extend (h : Packed W e a') (v : Extends U W q) :
    Packed U e (fun y ↦ a' (q y)) := by
  obtain ⟨n,g⟩ := h
  obtain ⟨D,t⟩ := g.widths
  refine ⟨_,v.number g.start,⟨D,?_⟩,fun y _ _ _ hy ↦ g.data _ (v.use hy)⟩
  intro y
  rw [v.size]
  exact t _

theorem eq {b : α → γ} (h : Packed W e a') (he : ∀ x, a' x = b x) : Packed W e b :=
  (funext he) ▸ h

theorem split {z : α → γ × δ} (h : Packed W (e.pair d) z) :
    Packed W e (fun x ↦ (z x).1) ∧ Packed W d (fun x ↦ (z x).2) := by
  obtain ⟨n,g⟩ := h
  change W.Span n (fun x ↦ World.join (e.pack (z x).1) (d.pack (z x).2)) at g
  exact ⟨⟨_,g.split.1⟩,⟨_,g.split.2⟩⟩

theorem get (h : Packed W (e.array deflt) A) (hp : Num W.env p)
    (hi : ∀ x, p x < (A x).size) :
    Packed W e (fun x ↦ (A x)[p x]'(hi x)) := by
  obtain ⟨n,g⟩ := h
  change W.Span n (fun x ↦ e.arrayWords (A x)) at g
  have ht := Codec.arraySize g
  have hl : Num W.env (fun x ↦ (e.offsets (A x)).length) :=
    ht.eq (fun x ↦ (e.offsetsLength _).symm)
  unfold Codec.arrayWords at g
  have hh : Num W.env (fun x ↦ e.offset (A x) (p x)) :=
    g.tail.fst.read hp (fun x ↦ e.offsetsGet (A x) (hi x))
  exact ⟨_,(g.tail.snd hl).slice hh (fun x _ _ hj ↦ e.contentsGet _ (hi x) hj)⟩

theorem getD (h : Packed W (e.array deflt) A) (hp : Num W.env p)
    (hi : ∀ x, p x < (A x).size) (z : γ) :
    Packed W e (fun x ↦ (A x).getD (p x) z) :=
  (h.get hp hi).eq (fun x ↦ (Frame.getAt (hi x) _).symm)

theorem tab {f : (x : α) → Fin (n x) → γ}
    (h : Packed W (e.array deflt) (fun x ↦ Array.ofFn (f x))) (hp : Num W.env p)
    (hi : ∀ x, p x < n x) :
    Packed W e (fun x ↦ f x ⟨p x,hi x⟩) :=
  (h.get hp (fun x ↦ by rw [Array.size_ofFn]; exact hi x)).eq
    (by intro; simp only [Array.getElem_ofFn])

end Packed
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
