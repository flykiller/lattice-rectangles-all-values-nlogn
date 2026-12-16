import FastPrepCycles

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
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


variable {l D B : ℕ} {d : α → ℕ} {S : α → ℕ → Fin (l+1) → ℤ}
variable {u v : Fin (l+1) → ℤ} {fs : List (Formula (Fin (l+1)))}


theorem Recurrence.result (h : Recurrence W d S fs D) (hs : Scale.Sized W d)
    (hi : ∀ j, Z (env W) (fun x ↦ S x 0 j)) (j : Fin (l+1)) :
    Z (env W) (fun x ↦ S x (d x) j) := by
  obtain ⟨B,hB⟩ := hs
  apply Computes.z
  refine ⟨⟨D,fun x hx ↦ h.size x hx _ le_rfl _⟩,?_⟩
  intro k hk
  obtain ⟨u,L,C,t⟩ := produce (tuple (u := fun x ↦ S x 0) hi) k hk
  refine ⟨u.seq ((allow (loopPart k fs) B).seq (moveWord (k+j.val) k)),
    max L (k+2*(l+1)+Batch.depth fs),max C (Batch.scale D fs+3),?_⟩
  intro x hl a c w m s M hc g hr hx
  apply (t x (by omega) (by omega) g hr hx).seq
  rintro r R hy ⟨he,hk'⟩
  apply (h.run hk g hy (by omega) (by omega) (hB x g.large) (loadedOf he)).seq
  rintro v V hu ⟨hv,ht⟩
  apply (once (moveWordSpec (i := k+j.val) (j := k) g hu (by omega) (by omega))).weaken
  rintro T ⟨hs,hp⟩
  exact ⟨hs.trans (stored g.positiveWidth (hv j)),(hk'.chain ht le_rfl).chain
    (Keeps.single (by omega) (fun _ _ h' ↦ hp _ h')) le_rfl⟩

theorem iterate (hs : Scale.Sized W d)
    (counter : ∀ x i, S x i 0 = (↑(d x-i):ℤ))
    (size : ∃ D, ∀ x, 2^32 ≤ W.N x → ∀ i ≤ d x, ∀ j,
      Width.Small (D*precision (W.N x)) (S x i j))
    (start : ∀ j, Z (env W) (fun x ↦ S x 0 j))
    (step : ∀ j, Z (line d S) (fun y ↦ S y.1 (y.2.val+1) j)) (j : Fin (l+1)) :
    Z (env W) (fun x ↦ S x (d x) j) := by
  obtain ⟨D,t⟩ := size
  obtain ⟨fs,hf⟩ := tuple (u := fun y : Frame.Step d ↦ S y.1 (y.2.val+1)) step
  have h : Recurrence W d S fs D := ⟨counter,t,fun x i hi ↦ hf ⟨x,i,hi⟩⟩
  exact h.result hs start j

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
