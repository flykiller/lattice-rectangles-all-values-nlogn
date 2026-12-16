import FastPrepLongLoop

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


variable {l D B T' : ℕ} {d : α → ℕ} {S : α → ℕ → Fin (l+1) → ℤ}
variable {fs : List (Formula (Fin (l+1)))}

structure Timed (W : World α) (t : α → ℕ) (f : α → ℤ) : Prop where
  positive : ∀ x, 0 < t x
  build : ∀ k ≥ 20, ∃ (u : Fragment) (L C : ℕ),
    ∀ x, L ≤ W.N x → ∀ {a c w m : ℕ} {s : Bank w} {M : Mem w},
      C ≤ c → Size (W.N x) w a c → Ready m (W.N x) s M → W.loaded x m M →
      Within (t x) u a c m (W.N x) s M (fun T ↦ T k = (f x:Word w) ∧ Keeps (W.N x) k M T)

theorem Timed.extend (h : Timed W t f) (v : Frame.Extends U W q) :
    Timed U (fun y ↦ t (q y)) (fun y ↦ f (q y)) := by
  refine ⟨fun _ ↦ h.positive _,?_⟩
  intro k hk
  obtain ⟨u,L,C,s⟩ := h.build k hk
  refine ⟨u,L,C,?_⟩
  intro y hl a c w m s' M hc g hr hm
  rw [v.size] at hl g hr ⊢
  exact s _ hl hc g hr (v.use hm)

theorem Recurrence.timed (h : Recurrence W d S fs D)
    (hi : ∀ j, Z (env W) (fun x ↦ S x 0 j)) (j : Fin (l+1)) :
    Timed W (fun x ↦ precision (W.N x)+d x) (fun x ↦ S x (d x) j) := by
  refine ⟨fun x ↦ Nat.add_pos_left (precisionPos _) _,?_⟩
  intro k hk
  obtain ⟨u,L,C,t⟩ := produce (tuple (u := fun x ↦ S x 0) hi) k hk
  refine ⟨u.seq ((loopPart k fs).seq (moveWord (k+j.val) k)),
    max L (k+2*(l+1)+Batch.depth fs),max C (Batch.scale D fs+3),?_⟩
  intro x hl a c w m s M hc g hr hx
  have hp := precisionPos (W.N x)
  have hec := Nat.le_add_right (precision (W.N x)) (d x)
  apply ((t x (by omega) (by omega) g hr hx).lift hec).seq
  rintro r R hy ⟨he,hk'⟩
  apply (h.extended hk g hy (by omega) (by omega) (by omega : d x+1 ≤ precision (W.N x)+d x) (loadedOf he)).seq
  rintro v V hu ⟨hv,ht⟩
  apply ((once (moveWordSpec (i := k+j.val) (j := k) g hu (by omega) (by omega))).lift hec).weaken
  rintro T ⟨hs,hp⟩
  exact ⟨hs.trans (stored g.positiveWidth (hv j)),(hk'.chain ht le_rfl).chain
    (Keeps.single (by omega) (fun _ _ h' ↦ hp _ h')) le_rfl⟩

theorem timedIterate (W : World α)
    (counter : ∀ x i, S x i 0 = (↑(d x-i):ℤ))
    (size : ∃ D, ∀ x, 2^32 ≤ W.N x → ∀ i ≤ d x, ∀ j,
      Width.Small (D*precision (W.N x)) (S x i j))
    (start : ∀ j, Z (env W) (fun x ↦ S x 0 j))
    (step : ∀ j, Z (line d S) (fun y ↦ S y.1 (y.2.val+1) j)) (j : Fin (l+1)) :
    Timed W (fun x ↦ precision (W.N x)+d x) (fun x ↦ S x (d x) j) := by
  obtain ⟨D,t⟩ := size
  obtain ⟨fs,hf⟩ := tuple (u := fun y : Frame.Step d ↦ S y.1 (y.2.val+1)) step
  have h : Recurrence W d S fs D := ⟨counter,t,fun x i hi ↦ hf ⟨x,i,hi⟩⟩
  exact h.timed start j

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
