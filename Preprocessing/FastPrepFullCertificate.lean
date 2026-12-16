import FastPrepFullProgram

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


namespace Full
open Cells.Setup.Frame Directory
attribute [local irreducible] Relocate.limit Directory.words

/-- Both programs operate in the same memory, including the temporary area
of the preparation. The request starts from the actual output state. -/
theorem certificate :
    ∃ L B, ∀ a ≥ B, ∃ (prep ask : Program) (C R : ℕ), 0 < C ∧ 0 < R ∧
      ∀ N, 2^32 ≤ N → L ≤ N → ∀ m, Relocate.limit N ≤ m → m ≤ 2^(a*precision N) →
        Stages prep C N a m ∧ Directory.Exact ask R N (a*precision N) m := by
  obtain ⟨L,B,g⟩ := program
  obtain ⟨M,D,h⟩ := Directory.fixedAsk
  refine ⟨max L M,max B D,?_⟩
  intro a ha
  obtain ⟨p,C,hc,t⟩ := g a ((le_max_left _ _).trans ha)
  obtain ⟨q,R,hr,u⟩ := h a ((le_max_right _ _).trans ha)
  refine ⟨p,q,C,R,hc,hr,?_⟩
  intro N hn hl m hm hw
  have hp := t N hn ((le_max_left _ _).trans hl) m hm hw
  refine ⟨hp,?_⟩
  obtain ⟨_,st,_,_,_,_,_,hv⟩ := hp
  exact u N hn ((le_max_right _ _).trans hl) m st.mem hv

end Full
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
