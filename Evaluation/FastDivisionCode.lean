import FastDivisionCorrect

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m b a k d L c : ℕ} {s : Bank w} {M : Mem w}

def divisionCode (a k : ℕ) :=
  loadDivision k ⋆ₘ refinePair a k ⋆ₘ Assignment.program a correct

def divisionTicks (a k : ℕ) :=
  k*(3*ticks a+100)+3*ticks a+9*count a+248

theorem divisionLen (a k : ℕ) :
    (divisionCode a k).len = k*(3*ticks a+100)+3*ticks a+255 := by
  rw [divisionCode,Code.len,Code.len,loadDivisionLen,refinePairLen,correctLen]
  ring

theorem divisionCodeSpec (ht : ArithmeticTables m N b M) (hs : Registers N b s) (hn : 8 ≤ N)
    (hb : b < w) (ha : w ≤ b*count a) (hm : M 1 = (d:Word w))
    (hd : 0 < d) (hx : d < 2^L) (hw : L+b ≤ w) (k : ℕ) :
    ∃ t T j, Run m (divisionCode a k) s M t T j ∧ j+1 ≤ divisionTicks a k ∧
      Registers N b t ∧ ArithmeticTables m N b T ∧ T 0 = M 0 ∧ T 1 = M 1 ∧
      (T 2,T 3) = wordDivide (auxView N M) (d:Word w) (M 0) (b:Word w)
        (Nat.log 2 d:Word w) k ∧ ∀ i ≥ 8, T i = M i := by
  obtain ⟨r,R,j,hc,hj,hg,hu,hr,hi⟩ := loadDivisionSpec ht hs hn ha hm hd hx hw k
  obtain ⟨u,U,hp,hs',ht',he',hi'⟩ := refinePairSpec hu hg hn hb ha hr k
  obtain ⟨t,T,hq,hv,ht'',he'',hi''⟩ := correctSpec ht' hs' hn hb ha he'
  refine ⟨t,T,_,hc.seq (hp.seq hq),?_,hv,ht'',he''.dividend,he''.divisor.trans hm.symm,
    Prod.ext he''.first he''.second,?_⟩
  · rw [refinePairLen,correctLen,divisionTicks,show 3*ticks a+100 = 3*ticks a+99+1 by omega,
      mul_add k (3*ticks a+99) 1,mul_one]
    omega
  · intro i hl
    exact (hi'' i hl).trans ((hi' i (by omega)).trans (hi i (by omega)))

theorem widthFacts (hc : 0 < c) (ha : divideWidth c ≤ a) :
    2 ≤ a ∧ divisionRounds c < a ∧ c+1 ≤ a := by
  have hh : 2^divisionRounds c ≤ (c+1)*2^divisionRounds c :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have := Nat.lt_two_pow_self (n:=divisionRounds c)
  unfold divideWidth divisionFactor at ha
  omega

theorem divisionFits (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a*precision N) (hk : k < a) :
    (divisionCode a k).len+64 < 2^w := by
  have hp : 32 < precision N := by
    by_contra! h
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h
    omega
  rw [divisionLen,Nat.lt_iff_add_one_le,he]
  calc
    _ ≤ a*(3*ticks a+100)+3*ticks a+255+64+1 := by gcongr
    _ ≤ 2^11*(a+1)^4 := by unfold ticks; ring_nf; omega
    _ ≤ 2^11*(2^a)^4 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=a)) _)
    _ = 2^(11+a*4) := by rw [pow_add,pow_mul]
    _ ≤ 2^(a*precision N) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith only [ha,hp])


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
