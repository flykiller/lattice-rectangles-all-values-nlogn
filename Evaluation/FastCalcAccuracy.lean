import FastCalcValue
import FastRadialFinal

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Series
attribute [local irreducible] RadialNode.prepare answer matrixBits Catalogue.columns
  Catalogue.bitsQ Transfer.line
variable {W N s l r : ℕ} {st : State W}

theorem correct (hn : 2^32 ≤ N) : RadialNode.Correct N := by
  obtain ⟨_,_,_,_,_,_,_,ht⟩ := RadialNode.uniform
  exact (ht N hn).2.2.1

theorem accurate (hw : 0 < W) (hn : 2^32 ≤ N) (hs : s < grid N) (hl : 1 ≤ l)
    (hr : r ≤ N.sqrt) (out : Batch.results st.mem 0 (twenty (answer N s l r))) :
    T06.accurate 1 N s l r st := by
  intro w p
  obtain ⟨h,hz,herr⟩ := correct hn s l r hs hl hr w p
  have hd : 0 < (answer N s l r w p).den := by unfold answer; exact h
  obtain ⟨hp,he⟩ := five (st := st) hw (block out w p) hd
  refine ⟨hp,?_,?_⟩
  · intro hempty
    rw [he]
    unfold answer
    exact hz hempty
  · rw [he,Nat.cast_one]
    unfold answer
    exact herr

theorem accurateAt {C : ℕ} (hc : 0 < C) (hw : 0 < W)
    (hn : 2^32 ≤ N) (hs : s < grid N) (hl : 1 ≤ l) (hr : r ≤ N.sqrt)
    (out : Batch.results st.mem 0 (twenty (answer N s l r))) :
    T06.accurate C N s l r st := by
  intro w p
  obtain ⟨hp,hz,he⟩ := accurate hw hn hs hl hr out w p
  exact ⟨hp,hz,he.trans (Nat.cast_le.mpr hc)⟩

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
