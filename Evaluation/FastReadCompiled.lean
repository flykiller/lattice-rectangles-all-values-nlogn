import FastReadRecovered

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

namespace Directory
open Calc
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Transfer.line
  RadialNode.prepare Calc.samples answer

/-- A single code block, with no supplied operands except the four query
    cells and the persistent image. Works for every call including l > r. -/
theorem compiled (D : ℕ) :
    ∃ (u : Fragment) (L c B : ℕ), 0 < c ∧
      ∀ a ≥ B, divideWidth c ≤ a ∧
      ∀ x : Args D, L ≤ x.N → ∀ m (s : Bank (a*precision x.N)) M,
        Ready m x.N s M → Input x m M →
        Fits (u.code a c).program x.N (a*precision x.N) m ∧
        ∃ (st : State (a*precision x.N)) (t b : ℕ),
          Runs (u.code a c).program m (⟨0,s,M⟩ : State (a*precision x.N)) st t b ∧
          t ≤ u.cost a c + 1 ∧ b ≤ 6*(a*precision x.N)*t ∧
          T06.accurate 1 x.N x.s x.l x.r st ∧
          Ready m x.N st.reg st.mem ∧ Stored m x.N st.mem := by
  obtain ⟨u,L,c,B,hc,h⟩ := World.query (recovered D)
  refine ⟨u,L,c,B,hc,?_⟩
  intro a ha
  obtain ⟨hd,t⟩ := h a ha
  refine ⟨hd,?_⟩
  intro x hx m s M hr hi
  obtain ⟨hf,st,j,b,hj,hb,ht,he,hs,hk⟩ :=
    t x x.large hx x.sample x.positive x.stop m s M hr hi
  exact ⟨hf,st,j,b,hj,hb,ht,he,hs,hi.data.keep hk⟩

end Directory
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
