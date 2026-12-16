import FastRamRecover
import FastCyclicRaw

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c R : ℕ} {s : Bank w} {M : Mem w} {x y : ℤ}

def floorTicks (a c : ℕ) := callTicks a c + 39

theorem floorRoom (hn : 2^32 ≤ N) (hc : 0 < c) (ha : divideWidth c ≤ a)
    (he : w = a*precision N) (hr : R < c*precision N) :
    R+1 < w := by
  have := (sizes hn (show 0 < a from lt_of_lt_of_le (by decide) (widthFacts hc ha).1)).1
  have := divisorRoom hc ha he
  omega

theorem runFloor (hn : 2^32 ≤ N) (hc : 0 < c) (ha : divideWidth c ≤ a)
    (he : w = a*precision N) (ht : ArithmeticTables m N (digitBits N) M)
    (h0 : (s 0).val = N) (h1 : s 1 = (x:Word w)) (h2 : s 2 = (y:Word w))
    (hx : Width.Small R x) (hy : Width.Small R y) (hp : 0 < y)
    (hr : R < c*precision N) :
    ∃ t T j, Run m (floorCall a c) s M t T j ∧ j+1 ≤ floorTicks a c ∧
      Registers N (digitBits N) t ∧ ArithmeticTables m N (digitBits N) T ∧
      t 2 = ((x/y:ℤ):Word w) ∧ ∀ i ≥ 9, T i = M i := by
  have hw := floorRoom hn hc ha he hr
  have h9 : 9 ≤ N := by omega
  obtain ⟨r,U,i,hc',hi,hu,hr0,hr1,hr2,hf,hU⟩ := saveSignSpec ht h9 hx hw h1
  have hd : 0 < y.toNat := by omega
  have h2' : r 2 = (y.toNat:Word w) := by
    rw [hr2,h2,← Int.cast_natCast,Int.toNat_of_nonneg hp.le]
  have hv : y.toNat ≤ 2^R := by
    have := (abs_le.mp hy).2
    exact_mod_cast (show (y.toNat:ℤ) ≤ 2^R by omega)
  have hl := Nat.pow_lt_pow_right (by decide : 1 < 2) hr
  obtain ⟨u,T,j,hj,hk,hg,ht',_,_,hq,_,hT⟩ := unsignedCall hn hc ha he hu (by rw [hr0,h0])
    hr1 h2' hd ((payloadBound hx).trans_lt hl) (hv.trans_lt hl)
  have hf' : (T 8).val = 0 ↔ 0 ≤ x := by rw [hT 8 le_rfl,hf]
  obtain ⟨t,l,hb,hb',hs,hv'⟩ := recoverSpec ht' hg h9 hp hq hf'
  exact ⟨_,_,_,hc'.seq (hj.seq hb),by unfold floorTicks; omega,hs,ht',hv',
    fun i hi' ↦ (hT i (by omega)).trans (hU i hi')⟩

theorem floorRuns (hn : 2^32 ≤ N) (hc : 0 < c) (ha : divideWidth c ≤ a)
    (he : w = a*precision N) (ht : ArithmeticTables m N (digitBits N) M)
    (h0 : (s 0).val = N) (h1 : s 1 = (x:Word w)) (h2 : s 2 = (y:Word w))
    (hx : Width.Small R x) (hy : Width.Small R y) (hp : 0 < y)
    (hr : R < c*precision N) :
    ∃ (st : State w) (j cost : ℕ),
      Runs (floorCall a c).program m (⟨0,s,M⟩ : State w) st j cost ∧ j ≤ floorTicks a c ∧
      cost ≤ 6*w*j ∧ ArithmeticTables m N (digitBits N) st.mem ∧
      decode (st.reg 2) = x/y ∧ ∀ i ≥ 9, st.mem i = M i := by
  obtain ⟨t,T,j,hj,hk,_,hu,hq,hi⟩ := runFloor hn hc ha he ht h0 h1 h2 hx hy hp hr
  have hw := floorRoom hn hc ha he hr
  have hm := ht.products.table.room
  obtain ⟨k,hb,hs⟩ := hj.finish (by omega) (by omega)
  refine ⟨_,_,_,hb,hk,hs,hu,?_,hi⟩
  exact (congrArg decode hq).trans (decoded (hx.div hp) hw)


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
