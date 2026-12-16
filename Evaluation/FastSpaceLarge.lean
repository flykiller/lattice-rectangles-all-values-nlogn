import FastSpaceAllocation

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

theorem accurateUp {x y l r : ℕ} {st : State w}
    (h : T06.accurate x N y l r st) (hz : x ≤ C) :
    T06.accurate C N y l r st := by
  intro v t
  obtain ⟨hp,he,ha⟩ := h v t
  exact ⟨hp,he,ha.trans (Nat.cast_le.mpr hz)⟩

theorem Allocation.service (h : Allocation p q C R K N a)
    (hs : K+9 ≤ D) (hc : C ≤ D) (hr : R ≤ D) :
    T06.service p q D N (a*precision N) := by
  obtain ⟨hp,st,k,b,hk,hb,_,hvalid⟩ := h.build
  refine ⟨K*N,k,b,st,Directory.Valid (K*N) N,hp,h.read.1,h.size,
    h.words.trans (Nat.mul_le_mul_right _ hs),h.queryIndex,hk,
    hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)),hvalid,?_⟩
  intro u hu s l r ht hi hj hx
  obtain ⟨v,t,c,hv,hd,_,_,ha,hg,_⟩ := h.read.2 u hu s l r ht hi hj hx
  exact ⟨v,t,c,hv,hd.trans hr,accurateUp ha (by omega),hg⟩

theorem largeService :
    ∃ K L B, ∀ a ≥ B, ∃ (p q : Program) (C R D : ℕ), 0 < D ∧
      ∀ N, 2^32 ≤ N → L ≤ N →
        Allocation p q C R K N a ∧ T06.service p q D N (a*precision N) := by
  obtain ⟨K,L,B,h⟩ := certificate
  refine ⟨K,L,B,?_⟩
  intro a ha
  obtain ⟨p,q,C,R,_,_,g⟩ := h a ha
  refine ⟨p,q,C,R,K+9+C+R,by omega,?_⟩
  intro N hn hl
  have t := g N hn hl
  exact ⟨t,t.service (by omega) (by omega) (by omega)⟩
end Cells.Service

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
