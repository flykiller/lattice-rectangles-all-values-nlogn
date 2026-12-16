import FastPrepAdded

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
variable {q : β → α} {Y' : Frame β} {p' : β → ℕ}

/-- Only use words before `n` to compute the address or length of the next record. -/
def before (X : Frame α) (n : α → ℕ) : World α where
  N := X.N
  loaded x m M := X.Sound x ∧ m = X.space x ∧ n x ≤ m ∧ M 9 = (X.N x : Word _) ∧
    ∀ i, base (X.N x) ≤ i → i < n x → M i = (X.data x i : Word _)
  keep := by
    intro w m k M T x hk h ht
    obtain ⟨hs,rfl,hn,hN,hM⟩ := h
    have hg := hs.large
    refine ⟨hs,rfl,hn,(ht 9 le_rfl (Or.inl (by omega))).trans hN,?_⟩
    intro i hi hx
    have := (baseAbove _).trans hi
    exact (ht i (by omega) (Or.inr this)).trans (hM i hi hx)

structure Extends (U : World β) (W : World α) (q : β → α) : Prop where
  size : ∀ y, U.N y = W.N (q y)
  use : ∀ {w m : ℕ} {M : Mem w} {y : β}, U.loaded y m M → W.loaded (q y) m M

namespace Extends
variable {U : World β} {W : World α} {V : World γ}

theorem trans {l : γ → β} (h : Extends V U l) (d : Extends U W q) :
    Extends V W (fun z ↦ q (l z)) :=
  ⟨fun z ↦ (h.size z).trans (d.size _),fun a ↦ d.use (h.use a)⟩

theorem scalar (h : Extends U W q) (hf : Z W.env f) :
    Z U.env (fun y ↦ f (q y)) := by
  obtain ⟨⟨D,d⟩,e⟩ := World.realize hf
  apply World.Reads.z
  refine ⟨⟨D,?_⟩,?_⟩
  · intro y
    rw [h.size]
    exact d _
  · intro k hk
    obtain ⟨u,L,C,t⟩ := e k hk
    refine ⟨u,L,C,?_⟩
    intro y hl a c w m s M hc g hr hm
    rw [h.size] at hl g hr ⊢
    exact t _ hl hc g hr (h.use hm)

theorem number (h : Extends U W q) (hn : Num W.env n) :
    Num U.env (fun y ↦ n (q y)) := h.scalar hn.val

end Extends

theorem advanceTo (hN : ∀ y, Y'.N y = X.N (q y))
    (hm : ∀ y, Y'.space y = X.space (q y))
    (hj : ∀ y, Y'.Sound y → n (q y) ≤ p' y)
    (hu : ∀ y, Y'.Sound y → ∀ i, i < n (q y) → Y'.data y i = X.data (q y) i) :
    Extends (Y'.before p') (X.before n) q := by
  refine ⟨hN,?_⟩
  intro w m M y h
  obtain ⟨hs,rfl,hp,hn,ht⟩ := h
  have he := hj y hs
  have hy : X.Sound (q y) :=
    ⟨by rw [← hN]; exact hs.large,by rw [← hN,← hm]; exact hs.room⟩
  refine ⟨hy,hm y,he.trans hp,by rw [← hN]; exact hn,?_⟩
  intro i hi hx
  rw [← hN] at hi
  rw [ht i hi (hx.trans_le he),hu y hs i hx]

theorem includeBefore (h : ∀ x, X.Sound x → n x ≤ X.space x) :
    Extends X.world (X.before n) id := by
  refine ⟨fun _ ↦ rfl,?_⟩
  intro w m M x hm
  obtain ⟨hs,rfl,hh⟩ := hm
  exact ⟨hs,rfl,h x hs,hh.input,fun i hi hx ↦ hh.data i hi (hx.trans_le (h x hs))⟩

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
