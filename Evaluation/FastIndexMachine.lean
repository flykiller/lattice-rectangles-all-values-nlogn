import FastIndexCost

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a x l r : ℕ} {s : Bank w} {M : Mem w}

open Line Level Assignment
attribute [local irreducible] Assignment.execute Assignment.program

def indexCode (a : ℕ) := Assignment.program a indexBoth

theorem indexRun (hn : 2^32 ≤ N) (ha : 7 ≤ a) (he : w = a*precision N)
    (ht : ArithmeticTables m N (digitBits N) M) (hs : Registers N (digitBits N) s)
    (hx : x < grid N) (hl : 1 ≤ l) (hu : l ≤ N.sqrt+1) (hr : r ≤ N.sqrt)
    (hp : IndexRequest N x l r M) :
    ∃ t T, Run m (indexCode a) s M t T (12*ticks a+7670) ∧
      Registers N (digitBits N) t ∧ ArithmeticTables m N (digitBits N) T ∧
      SavedBoth N x l r T ∧ ∀ i ≥ 48, T i = M i := by
  obtain ⟨_,hb,_,hc,_⟩ := sizes hn (by omega : 0 < a)
  rw [← he] at hb hc
  have hw : 7*precision N ≤ w := (Nat.mul_le_mul_right _ ha).trans_eq he.symm
  have hf : Assignment.slots indexBoth ≤ 48 := by decide
  obtain ⟨t,hj,hs',ht'⟩ := programSpec ht hs hb hc (hf.trans (by omega : 48 ≤ N))
  rw [bothLen] at hj
  exact ⟨t,_,hj,hs',ht',indexBothState hn hw hx hl hu hr hp,fun _ hi ↦ preserved (hf.trans hi)⟩

theorem indexMachine (hn : 2^32 ≤ N) (ha : 7 ≤ a) (he : w = a*precision N)
    (ht : ArithmeticTables m N (digitBits N) M) (hs : Registers N (digitBits N) s)
    (hx : x < grid N) (hl : 1 ≤ l) (hu : l ≤ N.sqrt+1) (hr : r ≤ N.sqrt)
    (hp : IndexRequest N x l r M) :
    Fits (indexCode a).program N w m ∧
    ∃ (st : State w) (c : ℕ),
      Runs (indexCode a).program m (⟨0,s,M⟩ : State w) st (12*ticks a+7671) c ∧
      c ≤ 6*w*(12*ticks a+7671) ∧
      Registers N (digitBits N) st.reg ∧ ArithmeticTables m N (digitBits N) st.mem ∧
      (∀ i ≥ 48, st.mem i = M i) ∧
      ∀ P, readBoth N x st.mem P = (Level.query N x P l r).data := by
  have hm := ht.products.table.room
  have hl' := ht.room.fits
  have hw : 0 < w := by have := (RegularCount.largeGrid hn).room; nlinarith
  refine ⟨Code.fits (by omega) (by omega) hl' ?_,?_⟩
  · rw [he]
    exact bothSpace hn ha
  obtain ⟨t,T,hj,hs',ht',hb,hk⟩ := indexRun hn ha he ht hs hx hl hu hr hp
  obtain ⟨c,hc,hz⟩ := hj.finish (by omega) hw
  exact ⟨_,c,hc,hz,hs',ht',hk,hb.matches⟩

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
