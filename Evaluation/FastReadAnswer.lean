import FastReadBatch
import FastCalcEvaluation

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
variable {q l r : α → ℕ}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  answer RadialNode.prepare commit

def Computes (W : World α) (q l r : α → ℕ) (u : Fragment) (L C : ℕ) : Prop :=
  ∀ x, L ≤ W.N x → ∀ {a c w m : ℕ} {s : Bank w} {M : Mem w},
    C ≤ c → Size (W.N x) w a c → Ready m (W.N x) s M → W.loaded x m M →
    u.Works a c m (W.N x) s M
      (fun T ↦ written (W.N x) (q x) (l x) (r x) T ∧ ∀ i ≥ W.N x, T i = M i)

theorem writeTwenty (d : Outputs W.env (fun x ↦ twenty (answer (W.N x) (q x) (l x) (r x)))) :
    ∃ (u : Fragment) (L C : ℕ), W.Computes q l r u L C := by
  obtain ⟨u,L,C,t⟩ := produce d 20 le_rfl
  refine ⟨u.seq (commit 20),L,C,?_⟩
  intro x hx a c w m s M hc g hr h₁
  apply (t x hx hc g hr h₁).seq
  rintro t T ht ⟨hv,hs⟩
  have hn := g.large
  apply (commitSpec g ht (by omega) (le_refl 20)).weaken
  rintro U ⟨hu,hk⟩
  constructor
  · have hh := transfer (st := (⟨0,t,U⟩ : State w)) (n₀:=0) hv (by
      simp only [lengthTwenty,Nat.add_zero]
      exact hu)
    exact hh
  · intro j hj
    rw [hk _ (by omega),hs j (by omega) (Or.inr hj)]

theorem sources (d : Sources W.env W.N q l r) :
    ∃ (u : Fragment) (L C : ℕ), W.Computes q l r u L C := writeTwenty d.formulas

theorem query (d : Sources W.env W.N q l r) :
    ∃ (u : Fragment) (L c B : ℕ), 0 < c ∧
      ∀ a ≥ B, divideWidth c ≤ a ∧
      ∀ x, 2^32 ≤ W.N x → L ≤ W.N x → q x < grid (W.N x) → 1 ≤ l x →
        r x ≤ (W.N x).sqrt → ∀ m (s : Bank (a*precision (W.N x))) M,
        Ready m (W.N x) s M → W.loaded x m M →
        Fits (u.code a c).program (W.N x) (a*precision (W.N x)) m ∧
        ∃ (st : State (a*precision (W.N x))) (t b : ℕ),
          Runs (u.code a c).program m (⟨0,s,M⟩ : State (a*precision (W.N x))) st t b ∧
          t ≤ u.cost a c + 1 ∧ b ≤ 6*(a*precision (W.N x))*t ∧
          T06.accurate 1 (W.N x) (q x) (l x) (r x) st ∧
          Ready m (W.N x) st.reg st.mem ∧ ∀ i ≥ W.N x, st.mem i = M i := by
  obtain ⟨u,L,C,t⟩ := sources d
  obtain ⟨B,hb⟩ := u.finish (Nat.succ_pos C)
  refine ⟨u,L,C+1,B,by omega,?_⟩
  intro a ha
  obtain ⟨hd,hf⟩ := hb a ha
  refine ⟨hd,?_⟩
  intro x hn hl hq h₁ h₂ m s M hr h
  have hz : Size (W.N x) (a*precision (W.N x)) a (C+1) := ⟨hn,by omega,hd,rfl⟩
  obtain ⟨hf',st,k,b,hk,hb',hc,hr',he,hs⟩ :=
    hf _ hn m s M _ hr (t x hl (by omega) hz hr h)
  exact ⟨hf',st,k,b,hk,hb',hc,he.accurate hz.positiveWidth hn hq h₁ h₂,hr',hs⟩
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
