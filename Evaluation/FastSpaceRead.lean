import FastSpaceStart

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
variable {y l r : ℕ}

def Answered (v : Fragment) (K L a c N y l r E : ℕ) (st : State (a*precision N)) :=
  ∃ (out : State (a*precision N)) (t b : ℕ),
    Runs (ask L v a c).program (K*N) (T06.request st N y l r) out t b ∧
    t ≤ askCost L v a c + 1 ∧ b ≤ 6*(a*precision N)*t ∧ T06.accurate E N y l r out ∧
    Invariant K L N out.mem ∧ ∀ i ≥ N, out.mem i = st.mem i

include h p in
theorem Engine.bigRead (hc : C ≤ c) (hl : L ≤ N) (st : State (a*precision N))
    (ht : Invariant K L N st.mem) (hy : y < Rectangles.Analysis.grid N) (hi : 1 ≤ l) (hj : l ≤ N.sqrt+1)
    (hr : r ≤ N.sqrt) (he : 1 ≤ B) :
    Answered v K L a c N y l r B st := by
  let x : Directory.Args D :=
    ⟨N,y,l,r,p.size.large,hy,hi,hj,hr,h.bound _ p.size.large⟩
  rw [Invariant,ite_eq_left hl] at ht
  obtain ⟨s,T,k,hk,hb,ho,hv,hs⟩ := h.query x hl st hc p.size ht
  have hn : (Directory.initial st x 0).val = N := valNat p.n
  have t := Choose.large (u := ShortRange.query) hn p.threshold p.size.positiveWidth hl rfl rfl hk
  obtain ⟨b,hb',hc'⟩ := t.finish ((by decide : 0 < 20).trans_le p.low) p.size.positiveWidth
  refine ⟨_,_,_,hb',?_,hc',accurateUp ?_ he,?_,hs⟩
  · exact (Nat.succ_le_succ (Nat.add_le_add_left hb _)).trans (Nat.le_succ _)
  · exact ho.accurate p.size.positiveWidth p.size.large hy hi hr
  · rw [Invariant,ite_eq_left hl]
    exact hv

include p in
theorem Room.smallRead (hl : N < L) (st : State (a*precision N))
    (ht : Invariant K L N st.mem) (hy : y < Rectangles.Analysis.grid N) (hj : l ≤ N.sqrt+1)
    (hr : r ≤ N.sqrt) (he : ShortRange.worst L ≤ B) :
    Answered v K L a c N y l r B st := by
  let s := (T06.request st N y l r).reg
  have hn : (s 0).val = N := valNat p.n
  have t := Choose.small (v := v.code a c) hn p.threshold p.size.positiveWidth hl
    (ShortRange.idle (m := K*N) _ st.mem)
  obtain ⟨b,hb,hc⟩ := t.finish ((by decide : 0 < 20).trans_le p.low) p.size.positiveWidth
  refine ⟨_,_,_,hb,?_,hc,?_,ht,fun _ _ ↦ rfl⟩
  · unfold askCost
    omega
  · rw [Invariant,ite_eq_right (not_le.mpr hl)] at ht
    exact ShortRange.all p.size.positiveWidth ht hl hy hj hr he

include h p in
theorem Engine.read (hc : C ≤ c) (st : State (a*precision N)) (ht : Invariant K L N st.mem)
    (hy : y < Rectangles.Analysis.grid N) (hi : 1 ≤ l) (hj : l ≤ N.sqrt+1) (hr : r ≤ N.sqrt) :
    Answered v K L a c N y l r (total K L u v a c) st := by
  by_cases hl : L ≤ N
  · exact h.bigRead p hc hl st ht hy hi hj hr
      ((by omega : 1 ≤ K+9).trans limits.1)
  · exact p.smallRead (lt_of_not_ge hl) st ht hy hj hr limits.2.2.2.1
end Cells.Service

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
