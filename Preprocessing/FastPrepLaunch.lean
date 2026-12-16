import FastPrepStart

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

variable {u : Code} {P : Mem w → Prop}

/-- Only the continuation's executions are charged here. Its input has
    the arithmetic tables and the saved input word, with the rest blank. -/
def Fills (N m w c : ℕ) (u : Code) (P : Mem w → Prop) : Prop :=
  ∀ s M, Ready m N s M → Blank N M →
    ∃ t T b, Run m u s M t T b ∧ b ≤ c*(N+1)*precision N ∧ P T

theorem joined (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N)
    (hm : divisionSpace N ≤ m) (hw : m ≤ 2^w) (h : Fills N m w c u P) :
    ∃ t T j, Run m (boot ⋆ₘ u) (init w N).reg (init w N).mem t T j ∧
      j+1 ≤ (114+c)*(N+1)*precision N ∧ P T := by
  obtain ⟨s,M,k,hk,hb,hr,ht⟩ := start hn ha he hm hw
  obtain ⟨t,T,b,hu,hc,hp⟩ := h s M hr ht
  refine ⟨t,T,_,hk.seq hu,?_,hp⟩
  rw [Nat.add_mul 114,Nat.add_mul]
  have hh := Nat.add_le_add (hb.trans (tickBound _)) hc
  omega

theorem launch (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N)
    (hm : divisionSpace N ≤ m) (hw : m ≤ 2^w) (h : Fills N m w c u P)
    (hl : (boot ⋆ₘ u).len < 2^w) :
    Fits (boot ⋆ₘ u).program N w m ∧
    ∃ (st : State w) (j b : ℕ), Runs (boot ⋆ₘ u).program m (init w N) st j b ∧
      j ≤ (114+c)*(N+1)*precision N ∧ b ≤ 6*a*(114+c)*(N+1)*precision N^2 ∧ P st.mem := by
  obtain ⟨t,T,j,hj,hk,hp⟩ := joined hn ha he hm hw h
  have hx := (tableRoom hn ha he).1
  unfold divisionSpace at hm
  obtain ⟨b,hb,hb'⟩ := hj.finish (by omega) (by omega)
  exact ⟨Code.fits (by omega) (by omega) hw hl,_,_,_,hb,hk,bitBound he hb' hk,hp⟩
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
