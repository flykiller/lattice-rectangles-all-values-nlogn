import FastReadLevel
import FastCalcOutput

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

open Calc
variable {vs : α → List ℤ}

def Produces (W : World α) (vs : α → List ℤ) : Prop :=
  ∀ k ≥ 20, ∃ (u : Fragment) (L C : ℕ),
    ∀ x, L ≤ W.N x → ∀ {a c w m : ℕ} {s : Bank w} {M : Mem w},
      C ≤ c → Size (W.N x) w a c → Ready m (W.N x) s M → W.loaded x m M →
      u.Works a c m (W.N x) s M
        (fun T ↦ Batch.results T k (vs x) ∧ Keeps (W.N x) k M T)

theorem producesNil (W : World α) : W.Produces (fun _ ↦ []) := by
  intro k _
  refine ⟨script [],0,0,?_⟩
  intro x _ a c w m s M _ g h _
  apply (scriptWorks g h (us:=[]) (Nat.zero_le _)).weaken
  rintro T rfl
  exact ⟨True.intro,fun _ _ _ ↦ rfl⟩

theorem producesCons (hf : W.Reads f) (ht : W.Produces vs) :
    W.Produces (fun x ↦ f x :: vs x) := by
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

theorem produceFormulas (fs : List (Formula {f : α → ℤ // W.Reads f}))
    (h : ∀ x, Batch.valid (W.env x) fs) :
    W.Produces (fun x ↦ fs.map (Formula.eval (W.env x))) := by
  induction fs with
  | nil => exact W.producesNil
  | cons e es ih =>
    exact producesCons (W.expression e (fun x ↦ (h x).1)) (ih (fun x ↦ (h x).2))

theorem produce (h : Outputs W.env vs) : W.Produces vs := by
  obtain ⟨fs,hf⟩ := h
  have he : (fun x ↦ fs.map (Formula.eval (W.env x))) = vs := funext (fun x ↦ (hf x).2)
  rw [← he]
  exact produceFormulas fs (fun x ↦ (hf x).1)
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
