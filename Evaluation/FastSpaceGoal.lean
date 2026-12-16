import FastSpaceRead

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k B C D K L R : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Service
open Line Line.Fixed RegularCount Tensor World World.Directory Setup Setup.SeriesWork
attribute [local irreducible] Directory.words Relocate.limit

variable {u v : Fragment}

/- Every fragment and all thresholds are chosen before N is supplied. -/

variable (h : Engine u v K L C D) (p : Room u v K L a c N)

theorem askTime : askCost L v a c + 1 ≤ total K L u v a c := by unfold total; omega

include h p in
theorem Engine.prepared (hc : C ≤ c) :
    ∃ (st : State (a*precision N)) (j b : ℕ),
      Runs (setup L u a c).program (K*N) (init (a*precision N) N) st j b ∧
      j ≤ firstCost L u a c*(N+1)*precision N ∧
      b ≤ 6*a*firstCost L u a c*(N+1)*precision N^2 ∧ Invariant K L N st.mem := by
  obtain ⟨t,T,k,hk,hb,ho⟩ := h.start p hc
  obtain ⟨b,hb',hc'⟩ := hk.finish ((by decide : 0 < 20).trans_le p.low) p.size.positiveWidth
  exact ⟨_,_,_,hb',hb,bitBound rfl hc' hb,ho⟩

include h p in
theorem Engine.service (hc : C ≤ c) :
    T06.service (setup L u a c).program (ask L v a c).program
      (total K L u v a c) N (a*precision N) := by
  obtain ⟨st,j,b,hj,hb,_,ho⟩ := h.prepared p hc
  refine ⟨K*N,j,b,st,Invariant K L N,p.setup,p.ask,p.low,
    wordBudget.trans (Nat.mul_le_mul_right _ limits.1),p.grid,hj,
    hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ limits.2.1)),ho,?_⟩
  intro t ht y l r hy hi hl hr
  obtain ⟨o,k,cost,hk,ha,_,he,hv,_⟩ := h.read p hc t ht hy hi hl hr
  exact ⟨o,k,cost,hk,ha.trans askTime,he,hv⟩

theorem uniform :
    ∃ B, ∀ a ≥ B, 0 < a ∧ ∃ (prep ask : Program) (C : ℕ), 0 < C ∧
      ∀ N, 2^32 ≤ N → T06.service prep ask C N (a*precision N) := by
  obtain ⟨u,v,K,L,C,D,h⟩ := engine
  obtain ⟨B,hb⟩ := chooseWidth u v K L (C+1)
  refine ⟨B,?_⟩
  intro a ha
  have g := hb a ha
  have hd := g.width
  refine ⟨by omega,(setup L u a (C+1)).program,(ask L v a (C+1)).program,
    total K L u v a (C+1),lt_of_lt_of_le (by omega : 0 < K+9) limits.1,?_⟩
  intro N hn
  exact h.service (h.available g (Nat.succ_pos _) hn) (Nat.le_succ C)

theorem goal : T06.Goal := by
  obtain ⟨B,g⟩ := uniform
  obtain ⟨ha,p,q,C,hc,h⟩ := g B le_rfl
  exact ⟨p,q,B,C,ha,hc,h⟩
end Cells.Service

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
