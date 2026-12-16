import FastReadCompiled
import FastReadEntry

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
variable {D L C : ℕ} {u : Fragment}

def invoke (u : Fragment) : Fragment where
  code a c := entry ⋆ₘ u.code a c
  cost a c := 62 + u.cost a c
  length a c ha := by
    rw [Code.len,entryLen]
    exact Nat.add_le_add_left (u.length a c ha) _
  cubic c := (Cubic.const 62).add (u.cubic c)

def Answers (D : ℕ) (u : Fragment) (L C : ℕ) :=
  ∀ (x : Args D), L ≤ x.N → ∀ {w a c m : ℕ} (st : State w), C ≤ c → Size x.N w a c →
    Valid m x.N st.mem → ∃ t T b, Run m (u.code a c) (initial st x) st.mem t T b ∧
      b ≤ u.cost a c ∧ written x.N x.s x.l x.r T ∧ Valid m x.N T ∧
      ∀ i ≥ x.N, T i = st.mem i

theorem invokeSpec (h : (context D).Computes Args.s Args.l Args.r u L C) :
    Answers D (invoke u) L C := by
  intro x hx w a c m st hc g ht
  obtain ⟨r,R,he,hr,hi,hk⟩ := entrySpec st x ht g
  obtain ⟨t,T,b,hb,hb',hs,hv,hk'⟩ := h x hx hc g hr hi
  have hh : ∀ i ≥ x.N, T i = st.mem i := fun i ij ↦ (hk' i ij).trans (hk i ij)
  exact ⟨t,T,_,he.seq hb,Nat.add_le_add le_rfl hb',hv,⟨hs.tables,ht.image.keep hh⟩,hh⟩

theorem answers (D : ℕ) : ∃ (u : Fragment) (L C : ℕ), Answers D u L C := by
  obtain ⟨u,L,C,h⟩ := code D
  exact ⟨_,L,C,invokeSpec h⟩

theorem call (h : Answers D u L C) (x : Args D) (hx : L ≤ x.N)
    (st : State w) (hc : C ≤ c) (g : Size x.N w a c) (ht : Valid m x.N st.mem)
    (hl : (u.code a c).len < 2^w) :
    Fits (u.code a c).program x.N w m ∧
    ∃ (last : State w) (j b : ℕ),
      Runs (u.code a c).program m (T06.request st x.N x.s x.l x.r) last j b ∧
      j ≤ u.cost a c + 1 ∧ b ≤ 6*w*j ∧ T06.accurate 1 x.N x.s x.l x.r last ∧
      Valid m x.N last.mem ∧ ∀ i ≥ x.N, last.mem i = st.mem i := by
  obtain ⟨t,T,k,hk,hb,he,hu,hs⟩ := h x hx st hc g ht
  have hm := ht.room
  have hw := ht.tables.room.fits
  obtain ⟨b,hb',hb''⟩ := hk.finish (by omega) g.positiveWidth
  exact ⟨Code.fits hm.le (hm.trans_le hw) hw hl,_,_,_,hb',Nat.succ_le_succ hb,hb'',
    he.accurate g.positiveWidth x.large x.sample x.positive x.stop,hu,hs⟩

end Directory
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
