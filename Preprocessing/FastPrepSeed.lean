import FastPrepValues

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

variable {vs : α → List ℤ}

def Produces (W : World α) (vs : α → List ℤ) : Prop :=
  ∀ k ≥ 20, ∃ (u : Fragment) (L C : ℕ),
    ∀ x, L ≤ W.N x → ∀ {a c w m : ℕ} {s : Bank w} {M : Mem w},
      C ≤ c → Size (W.N x) w a c → Ready m (W.N x) s M → W.loaded x m M →
      Work u a c m (W.N x) s M
        (fun T ↦ Batch.results T k (vs x) ∧ Keeps (W.N x) k M T)

theorem producesNil (W : World α) : Produces W (fun _ ↦ []) := by
  intro k _
  refine ⟨script [],0,0,?_⟩
  intro x _ a c w m s M _ g h _
  apply (once (scriptWorks g h (us:=[]) (Nat.zero_le _))).weaken
  rintro T rfl
  exact ⟨True.intro,fun _ _ _ ↦ rfl⟩

theorem producesCons (hf : Computes W f) (ht : Produces W vs) :
    Produces W (fun x ↦ f x :: vs x) := by
  obtain ⟨D,hd⟩ := hf.narrow
  intro k hk
  obtain ⟨u,L,C,t⟩ := hf.build k hk
  obtain ⟨v,R,B,b⟩ := ht (k+1) (by omega)
  refine ⟨u.seq v,max L R,max (D+3) (max C B),?_⟩
  intro x hx a c w m s M hc g hr h₁
  apply (t x (by omega) (by omega) g hr h₁).seq
  rintro r T hT ⟨he,hk'⟩
  apply (b x (by omega) (by omega) g hT (W.keep hk h₁ hk')).weaken
  rintro U ⟨hu,hs⟩
  have hw := g.room (precRoom (D:=D) g.large (by omega))
  refine ⟨⟨?_,hu⟩,hk'.chain hs (by omega)⟩
  rw [hs k (by omega) (Or.inl (Nat.lt_succ_self _)),he]
  exact decoded (hd x g.large) (by omega)

theorem produceFormulas (fs : List (Formula {f : α → ℤ // Computes W f}))
    (h : ∀ x, Batch.valid ((env W) x) fs) :
    Produces W (fun x ↦ fs.map (Formula.eval ((env W) x))) := by
  induction fs with
  | nil => exact producesNil W
  | cons e es ih =>
    exact producesCons (expression W e (fun x ↦ (h x).1)) (ih (fun x ↦ (h x).2))

theorem produce (h : Outputs (env W) vs) : Produces W vs := by
  obtain ⟨fs,hf⟩ := h
  have he : (fun x ↦ fs.map (Formula.eval ((env W) x))) = vs := funext (fun x ↦ (hf x).2)
  rw [← he]
  exact produceFormulas fs (fun x ↦ (hf x).1)

theorem tuple {ι : Type} {E : α → ι → ℤ} {l : ℕ} {u : α → Fin l → ℤ}
    (h : ∀ i, Z E (fun x ↦ u x i)) : Outputs E (fun x ↦ List.ofFn (u x)) := by
  induction l with
  | zero =>
    simp only [List.ofFn_zero]
    exact Outputs.nil
  | succ l ih =>
    simp only [List.ofFn_succ]
    exact Outputs.cons (h 0) (ih (u := fun x j ↦ u x j.succ) (fun j ↦ h j.succ))

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
