import FastPrepSave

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

namespace Frame
open World
variable {xs : α → List ℤ} {d : Codec γ} {y : α → γ}

structure Contains (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) : Prop where
  low : ∀ x, X.Sound x → base (X.N x) ≤ n x
  high : ∀ x, X.Sound x → n x + (xs x).length ≤ X.space x
  same : ∀ x, X.Sound x → ∀ i z, (xs x)[i]? = some z → X.data x (n x+i) = z

theorem contains (X : Frame α) (n : α → ℕ) (xs : α → List ℤ)
    (hl : ∀ x, X.Sound x → base (X.N x) ≤ n x)
    (hh : ∀ x, X.Sound x → n x + (xs x).length ≤ X.space x) :
    (X.after n xs).Contains n xs :=
  ⟨fun x h ↦ hl x ⟨h.large,h.room⟩,fun x h ↦ hh x ⟨h.large,h.room⟩,
    fun x _ _ _ he ↦ Image.inside he (X.data x) (n x)⟩

theorem Contains.span (hc : X.Contains n xs) (hn : Num X.world.env n)
    (hw : ∃ D, ∀ x, 2^32 ≤ X.N x → ∀ z ∈ xs x, Width.Small (D*precision (X.N x)) z) :
    X.world.Span n xs := by
  refine ⟨hn,hw,?_⟩
  intro x m w M hx i z he
  obtain ⟨hs,rfl,hm⟩ := hx
  have hh := hc.high x hs
  have hl := hc.low x hs
  have hi := (List.getElem?_eq_some_iff.mp he).choose
  have hb : n x+i < X.space x := by omega
  exact ⟨hb,by rw [hm.data _ (by omega) hb,hc.same x hs i z he]⟩

theorem view (hc : X.Contains n (fun x ↦ d.pack (y x))) (hn : Num X.world.env n)
    (hw : ∃ D, ∀ x, 2^32 ≤ X.N x →
      ∀ z ∈ d.pack (y x), Width.Small (D*precision (X.N x)) z) :
    d.view X.world y :=
  d.load (hc.span hn hw)

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
