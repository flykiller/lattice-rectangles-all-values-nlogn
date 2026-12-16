import FastDivisionSpace

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N a : ℕ} {s : Bank w}

def prepareArithmetic : Code := setup ⋆ₘ extraTables

theorem prepareArithmeticLen : prepareArithmetic.len < 2^8 := by decide

theorem prepareArithmeticSpec (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N)
    (h0 : (s 0).val = N) (M : Mem w) :
    ∃ t T j, Run (divisionSpace N) prepareArithmetic s M t T j ∧
      j+1 ≤ 5*precision N+60*N+37 ∧ (t 0).val = N ∧
      Registers N (digitBits N) t ∧ Saved (divisionSpace N) N (digitBits N) T ∧
      AuxData N (digitBits N) T ∧ (∀ i < N, T i = M i) ∧
      ∀ i ≥ divisionSpace N, T i = M i := by
  obtain ⟨hl,hw⟩ := divisionRoom hn ha he
  have hr : tableSpace N ≤ divisionSpace N := (Nat.le_add_right ..).trans hl
  obtain ⟨_,hx,ht⟩ := tableRoom hn ha he
  have hb : radix (digitBits N)*radix (digitBits N) ≤ N := (sizes hn (by omega : 0 < a)).2.2.1
  have hp : radix (digitBits N)^2 < 2^w := by rw [pow_two]; omega
  obtain ⟨u,U,hc,hN,hg,hs,hu⟩ := setupSpec hn ha he h0 M
  obtain ⟨t,T,k,hk,hj,hn',hv,hT,hi⟩ :=
    extraTablesSpec hg hN ht.shift hp hl (hl.trans_lt hw) U
  have hf := hs.extend (T:=T) hr hw.le (fun i h ↦ hi i (.inl h))
  refine ⟨t,T,_,.seq (hc.extend hr) hk,?_,hn',hv,hf,hT,?_,?_⟩
  · have := extraCost hb
    have := setupCost hn
    omega
  · intro i h
    exact (hi i (.inl (by unfold tableSpace; omega))).trans (hu i (.inl h))
  · intro i h
    have := ht.room
    exact (hi i (.inr (by omega))).trans (hu i (.inr (by omega)))

theorem prepareArithmeticRuns (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N) :
    Fits prepareArithmetic.program N w (divisionSpace N) ∧ divisionSpace N+9 = 3*N+11 ∧
    ∃ (st : State w) (j cost : ℕ),
      Runs prepareArithmetic.program (divisionSpace N) (init w N) st j cost ∧
      j ≤ 5*precision N+60*N+37 ∧ cost ≤ 6*w*j ∧ (st.reg 0).val = N ∧
      Registers N (digitBits N) st.reg ∧ Saved (divisionSpace N) N (digitBits N) st.mem ∧
      AuxData N (digitBits N) st.mem ∧ ∀ i < N, st.mem i = wrap w 0 := by
  obtain ⟨hp,hN,_⟩ := tableRoom hn ha he
  have hw := (divisionRoom hn ha he).2
  have hs : ((init w N).reg 0).val = N := valNat (by omega : N < 2^w)
  obtain ⟨t,T,j,hr,hj,ht,hg,hd,hu,hz,_⟩ := prepareArithmeticSpec hn ha he hs (init w N).mem
  obtain ⟨b,hb,hc⟩ := hr.finish (by unfold divisionSpace; omega) (by omega)
  exact ⟨Code.fits (by unfold divisionSpace; omega) (by omega) hw.le
    (prepareArithmeticLen.trans_le (by omega)),rfl,⟨prepareArithmetic.len,t,T⟩,j+1,b,
    hb,hj,hc,ht,hg,hd,hu,hz⟩

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
