import FastSpaceRoom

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

def Invariant (K L N : ℕ) (M : Mem w) :=
  if L ≤ N then Directory.Valid (K*N) N M else M = ShortRange.blank w

variable (h : Engine u v K L C D) (p : Room u v K L a c N)

include h p in
theorem Engine.bigStart (hc : C ≤ c) (hl : L ≤ N) :
    ∃ t T b, Run (K*N) (Service.setup L u a c) (init (a*precision N) N).reg
      (init (a*precision N) N).mem t T b ∧ b+1 ≤ firstCost L u a c*(N+1)*precision N ∧
        Directory.Valid (K*N) N T := by
  have ha := (widthFacts p.size.positive p.size.factor).1
  obtain ⟨t,T,k,hk,hb,ho⟩ :=
    joined p.size.large ha rfl ((Full.low _).trans p.limit) p.fit (h.first hl hc p.size p.limit)
  have he : ((init (a*precision N) N).reg 0).val = N := valNat p.n
  exact ⟨_,_,_,Choose.large he p.threshold p.size.positiveWidth hl rfl rfl hk,charge hb,ho⟩

include p in
theorem Room.smallStart (hl : N < L) :
    ∃ t T b, Run (K*N) (Service.setup L u a c) (init (a*precision N) N).reg
      (init (a*precision N) N).mem t T b ∧ b+1 ≤ firstCost L u a c*(N+1)*precision N ∧
        T = ShortRange.blank (a*precision N) := by
  let st := init (a*precision N) N
  have he : (st.reg 0).val = N := valNat p.n
  obtain ⟨t,g⟩ :=
    ShortRange.prepared (Choose.staged st.reg (wrap _ 1)) st.mem p.low p.fit
  refine ⟨_,_,_,Choose.small he p.threshold p.size.positiveWidth hl g,?_,rfl⟩
  apply Service.charge (k := 58)
  have t₀ : 114+u.cost a c ≤ (114+u.cost a c)*(N+1)*precision N :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos N)).trans (Nat.le_mul_of_pos_right _ (precisionPos N))
  omega

include h p in
theorem Engine.start (hc : C ≤ c) :
    ∃ t T b, Run (K*N) (Service.setup L u a c) (init (a*precision N) N).reg
      (init (a*precision N) N).mem t T b ∧ b+1 ≤ firstCost L u a c*(N+1)*precision N ∧
        Invariant K L N T := by
  by_cases hl : L ≤ N
  · simp only [Invariant,ite_eq_left hl]
    exact h.bigStart p hc hl
  · simp only [Invariant,ite_eq_right hl]
    exact p.smallStart (lt_of_not_ge hl)
end Cells.Service

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
