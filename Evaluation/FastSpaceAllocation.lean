import FastSpaceLimits

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k B C D K L R : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Service
open Line Line.Fixed RegularCount Tensor World World.Directory Setup Setup.SeriesWork
attribute [local irreducible] Directory.words Relocate.limit

variable {p q : Program}

/-- A single allocation covers the live data, temporary storage, the twenty
output slots, the eight registers and the instruction counter. -/
structure Allocation (p q : Program) (C R K N a : ℕ) : Prop where
  size : 20 ≤ K*N
  input : N ≤ K*N
  address : K*N ≤ 2^(a*precision N)
  queryIndex : grid N ≤ 2^(a*precision N)
  words : K*N+9 ≤ (K+9)*(N+1)
  bits : (K*N+9)*(a*precision N) ≤ (K+9)*a*(N+1)*precision N
  build : Full.Stages p C N a (K*N)
  read : Directory.Exact q R N (a*precision N) (K*N)

theorem allocated (h : Adequate K) :
    ∃ L B, ∀ a ≥ B, ∃ (p q : Program) (C R : ℕ), 0 < C ∧ 0 < R ∧
      ∀ N, 2^32 ≤ N → L ≤ N → Allocation p q C R K N a := by
  obtain ⟨L,B,g⟩ := Full.certificate
  refine ⟨L,max B (K+2),?_⟩
  intro a ha
  obtain ⟨p,q,C,R,hc,hr,t⟩ := g a ((le_max_left _ _).trans ha)
  refine ⟨p,q,C,R,hc,hr,?_⟩
  intro N hn hl
  have hw : K*N ≤ 2^(a*precision N) := fits (by omega)
  obtain ⟨hp,hq⟩ := t N hn hl (K*N) (h N hn) hw
  exact ⟨(capacity h hn).1,(capacity h hn).2,hw,gridRoom (by omega),wordBudget,bitBudget,hp,hq⟩

theorem certificate :
    ∃ K L B, ∀ a ≥ B, ∃ (p q : Program) (C R : ℕ), 0 < C ∧ 0 < R ∧
      ∀ N, 2^32 ≤ N → L ≤ N → Allocation p q C R K N a := by
  obtain ⟨K,h⟩ := peak
  exact ⟨K,allocated h⟩
end Cells.Service

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
