import FastStoreUniform
import FastReadReusable

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

namespace Directory
open Calc
variable {D m w a c : ℕ} {u : Fragment}

def Exact (ask : Program) (C N w m : ℕ) :=
  Fits ask N w m ∧
  ∀ (st : State w), Valid m N st.mem → ∀ s l r : ℕ,
    s < grid N → 1 ≤ l → l ≤ N.sqrt+1 → r ≤ N.sqrt →
    ∃ (last : State w) (t b : ℕ),
      Runs ask m (T06.request st N s l r) last t b ∧ t ≤ C ∧ b ≤ C*precision N ∧
      written N s l r last.mem ∧ T06.accurate 1 N s l r last ∧
      Valid m N last.mem ∧ ∀ i ≥ N, last.mem i = st.mem i

theorem Exact.handles {ask : Program} (h : Exact ask C N w m) :
    Handles ask C N w m := by
  refine ⟨h.1,?_⟩
  intro st hv s l r hs hi hj hk
  obtain ⟨out,t,b,hr,ht,hb,_,h⟩ := h.2 st hv s l r hs hi hj hk
  exact ⟨out,t,b,hr,ht,hb,h⟩

theorem exactRun (ha : Answers D u L C) (x : Args D) (hx : L ≤ x.N) (st : State w)
    (hc : C ≤ c) (g : Size x.N w a c) (ht : Valid m x.N st.mem) :
    ∃ (out : State w) (j b : ℕ),
      Runs (u.code a c).program m (T06.request st x.N x.s x.l x.r) out j b ∧
      j ≤ Pack.budget a (u.cost a c+1) ∧ b ≤ Pack.budget a (u.cost a c+1)*precision x.N ∧
      written x.N x.s x.l x.r out.mem ∧ T06.accurate 1 x.N x.s x.l x.r out ∧
      Valid m x.N out.mem ∧ ∀ i ≥ x.N, out.mem i = st.mem i := by
  obtain ⟨t,T,k,hk,hb,he,hu,hs⟩ := ha x hx st hc g ht
  have hm := ht.room
  obtain ⟨b,hr,hh⟩ := hk.finish (by omega) g.positiveWidth
  have hw := g.width
  rw [hw] at hh
  obtain ⟨hj,hb'⟩ := Pack.queryBound x.N a _ (Nat.succ_le_succ hb) hh
  exact ⟨_,_,_,hr,hj,hb',he,
    he.accurate g.positiveWidth x.large x.sample x.positive x.stop,hu,hs⟩

end Directory
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
