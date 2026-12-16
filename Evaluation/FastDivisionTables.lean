import FastDivisionStart

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m N b a i d L : ℕ} {M : Mem w}

structure ArithmeticTables (m N b : ℕ) (M : Mem w) : Prop where
  products : Saved m N b M
  extra : AuxData N b M
  room : AuxRoom m N b w

theorem ArithmeticTables.above {T : Mem w} (ht : ArithmeticTables m N b M)
    (hu : ∀ i ≥ N, T i = M i) : ArithmeticTables m N b T := by
  refine ⟨⟨⟨ht.products.table.fits,ht.products.table.room,?_⟩,?_,?_⟩,⟨?_,?_⟩,ht.room⟩
  · intro j hj k hk
    rw [hu _ (by omega),ht.products.table.read j hj k hk]
  · rw [hu N le_rfl,ht.products.shift]
  · rw [hu _ (by omega),ht.products.mask]
  · intro j hj
    rw [hu _ (by unfold tableSpace; omega),ht.extra.length j hj]
  · intro j hj hk
    exact (hu _ (by unfold tableSpace; omega)).trans (ht.extra.seed j hj hk)

theorem ArithmeticTables.below (ht : ArithmeticTables m N b M) (hi : i < N) (x : Word w) :
    ArithmeticTables m N b (Function.update M i x) :=
  ht.above (fun _ h ↦ Function.update_of_ne (by omega) _ _)

theorem seedCorrect (hu : AuxData N b M) (hd : 0 < d) (hx : d < 2^L) (hw : L+b ≤ w) :
    wordSeed (auxView N M) (d:Word w) (b:Word w) (Nat.log 2 d:Word w) =
      asWords w (Division.seed (2^b) (2^Nat.log 2 d) d) := by
  have ht := Nat.log_lt_of_lt_pow hd.ne' hx
  have hl : (2:ℤ)^Nat.log 2 d ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 hd.ne'
  have hh : (d:ℤ) < 2*2^Nat.log 2 d := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
    rw [pow_succ'] at h
    exact_mod_cast h
  have he := wordSeedEq hu.seed hl hh (by exact_mod_cast hx) ht hw
  rw [Int.cast_natCast] at he
  exact he

def AccessesSeeds (a N : ℕ) (st : State w) : Prop :=
  ∀ (T : Mem w) (i d L : ℕ), (∀ j ≥ N, T j = st.mem j) → i < N →
    T i = (d:Word w) → 0 < d → d < 2^L → L+digitBits N ≤ w →
    Fits (divisionStart i).program N w (divisionSpace N) ∧
    ∃ (t : Bank w) (j cost : ℕ),
      Runs (divisionStart i).program (divisionSpace N) (⟨0,st.reg,T⟩ : State w)
        ⟨(divisionStart i).len,t,T⟩ j cost ∧ j ≤ 2*i+9*count a+26 ∧ cost ≤ 6*w*j ∧
      Registers N (digitBits N) t ∧
      (t 2,t 1) = asWords w (Division.seed (2^digitBits N) (2^Nat.log 2 d) d)

theorem accessSeeds (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N)
    (st : State w) (hs : Registers N (digitBits N) st.reg)
    (ht : ArithmeticTables (divisionSpace N) N (digitBits N) st.mem) :
    AccessesSeeds a N st := by
  intro T i d L hT hi hD hd hx hw
  have hu := ht.above hT
  obtain ⟨_,hb,_,hg,_⟩ := sizes hn (by omega : 0 < a)
  have hc : w ≤ digitBits N*count a := he.trans_le hg
  have hm : N ≤ divisionSpace N := by unfold divisionSpace; omega
  have hp := (divisionRoom hn ha he).2
  obtain ⟨t,j,hj,hk,hr,_,hv⟩ :=
    divisionStartSpec hu.room hu.extra hs hc (hi.trans_le hm) hD hd hx hw
  obtain ⟨k,hrun,he'⟩ := hj.finish (by omega) (by omega)
  refine ⟨Code.fits hm (by omega) hp.le ?_,t,_,k,hrun,by omega,he',hr,
    hv.trans (seedCorrect hu.extra hd hx hw)⟩
  rw [divisionStartLen]
  unfold divisionSpace at hp
  omega

theorem seedService (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N) :
    Fits prepareArithmetic.program N w (divisionSpace N) ∧ divisionSpace N+9 = 3*N+11 ∧
    ∃ (st : State w) (j cost : ℕ),
      Runs prepareArithmetic.program (divisionSpace N) (init w N) st j cost ∧
      j ≤ 5*precision N+60*N+37 ∧ cost ≤ 6*w*j ∧ (∀ i < N, st.mem i = wrap w 0) ∧
      ArithmeticTables (divisionSpace N) N (digitBits N) st.mem ∧ AccessesSeeds a N st := by
  obtain ⟨hf,hr,st,j,c,hj,hk,hc,_,hs,ht,hu,hz⟩ := prepareArithmeticRuns hn ha he
  have hh : ArithmeticTables (divisionSpace N) N (digitBits N) st.mem :=
    ⟨ht,hu,auxRoomOf hn ha he⟩
  exact ⟨hf,hr,st,j,c,hj,hk,hc,hz,hh,accessSeeds hn ha he st hs hh⟩


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
