import FastDivisionInput

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c x d : ℕ} {s : Bank w} {M : Mem w}

theorem unsignedCall (hn : 2^32 ≤ N) (hc : 0 < c) (ha : divideWidth c ≤ a)
    (he : w = a*precision N) (ht : ArithmeticTables m N (digitBits N) M)
    (h0 : (s 0).val = N) (h1 : s 1 = (x:Word w)) (h2 : s 2 = (d:Word w))
    (hd : 0 < d) (hx : x < 2^(c*precision N)) (hu : d < 2^(c*precision N)) :
    ∃ t T j, Run m (divisionCall a c) s M t T j ∧ j+1 ≤ callTicks a c ∧
      Registers N (digitBits N) t ∧ ArithmeticTables m N (digitBits N) T ∧
      T 0 = (x:Word w) ∧ T 1 = (d:Word w) ∧ T 2 = ((x/d:ℕ):Word w) ∧
      T 3 = ((x%d:ℕ):Word w) ∧ ∀ i ≥ 8, T i = M i := by
  have ha' := (widthFacts hc ha).1
  obtain ⟨_,hb,_,hg,_⟩ := sizes hn (by omega : 0 < a)
  have hb' : digitBits N < w := hb.trans_eq he.symm
  have hp : 12 ≤ precision N := by
    by_contra! h
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (show precision N ≤ 11 by omega)
    omega
  obtain ⟨r,hr,hs,ht'⟩ := divisionInputSpec ht h0 (by omega) hb'
  let R := withInputs M (s 1) (s 2)
  have hX : R 0 = (x:Word w) := h1
  have hD : R 1 = (d:Word w) := h2
  obtain ⟨t,T,j,hj,hk,hg',ht'',hx',hd',hp',hi⟩ := divisionCodeSpec ht' hs
    (by omega) hb' (he.trans_le hg) hD hd hu (divisorRoom hc ha he) (divisionRounds c)
  have hw : divideWidth c * precision N ≤ w :=
    (Nat.mul_le_mul_right _ ha).trans_eq he.symm
  have hh := unsignedDivision ht'.extra.seed hp hc hw hd hu hx
  unfold R at hX
  rw [hX] at hp'
  have hv : (T 2,T 3) = (((x/d:ℕ):Word w),((x%d:ℕ):Word w)) := hp'.trans hh
  refine ⟨t,T,_,hr.seq hj,?_,hg',ht'',hx'.trans hX,hd'.trans hD,congrArg Prod.fst hv,
    congrArg Prod.snd hv,?_⟩
  · unfold callTicks
    omega
  · intro i hl
    rw [hi i hl,withInputs,Function.update_of_ne (by omega : i ≠ 1),
      Function.update_of_ne (by omega : i ≠ 0)]

def Divides (m N a c : ℕ) (M : Mem w) : Prop :=
  ∀ (s : Bank w) (x d : ℕ), (s 0).val = N → s 1 = (x:Word w) → s 2 = (d:Word w) →
    0 < d → x < 2^(c*precision N) → d < 2^(c*precision N) →
    ∃ (st : State w) (j cost : ℕ),
      Runs (divisionCall a c).program m (⟨0,s,M⟩ : State w) st j cost ∧ j ≤ callTicks a c ∧
      cost ≤ 6*w*j ∧ ArithmeticTables m N (digitBits N) st.mem ∧
      (st.mem 0).val = x ∧ (st.mem 1).val = d ∧
      (st.mem 2).val = x/d ∧ (st.mem 3).val = x%d ∧ ∀ i ≥ 8, st.mem i = M i

theorem unsignedCallRuns (hn : 2^32 ≤ N) (hc : 0 < c) (ha : divideWidth c ≤ a)
    (he : w = a*precision N) (ht : ArithmeticTables m N (digitBits N) M) :
    Divides m N a c M := by
  intro s x d h0 h1 h2 hd hx hu
  obtain ⟨t,T,j,hj,hk,hg,ht',hx',hd',hq,hr,hi⟩ :=
    unsignedCall hn hc ha he ht h0 h1 h2 hd hx hu
  have hm := ht.products.table.room
  have hw := divisorRoom hc ha he
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show c*precision N ≤ w by omega)
  have hp : 0 < w := by
    have := ht.room.fits
    by_contra! h
    rw [show w = 0 by omega,pow_zero] at this
    omega
  obtain ⟨b,hb,hb'⟩ := hj.finish (by omega) hp
  have he' := hx.trans_le hh
  have hf' := hu.trans_le hh
  refine ⟨_,_,b,hb,hk,hb',ht',?_,?_,?_,?_,hi⟩
  · exact (congrArg Fin.val hx').trans (valNat he')
  · exact (congrArg Fin.val hd').trans (valNat hf')
  · exact (congrArg Fin.val hq).trans (valNat ((Nat.div_le_self _ _).trans_lt he'))
  · exact (congrArg Fin.val hr).trans (valNat ((Nat.mod_lt _ hd).trans hf'))


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
