import FastRamSchool

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {w a N m b off R : ℕ} {x y : ℤ} {s : Bank w} {M : Mem w}

theorem addRowLen (i k : ℕ) : (addRow i k).len = 1 + k*(2*i+k+9) := by
  induction k with
  | zero => simp [addRow,Code.len,Block.len]
  | succ k ih =>
    rw [addRow,Code.len,addDigitLen,ih]
    ring

theorem rowsLen (i k : ℕ) : (rows k i).len = 1 + i*(1+k*(i+k+8)) := by
  induction i with
  | zero => simp [rows,Code.len,Block.len]
  | succ i ih =>
    rw [rows,Code.len,addRowLen,ih]
    ring

-- The cost is independent of the input and includes a final halt.
def ticks (a : ℕ) := 2+5*a+200*a^2+250*a^3

theorem ticksEq (a : ℕ) : (multiplyCode a).len+1 = ticks a := by
  rw [multiplyCode,rowsLen,count,ticks]
  ring

theorem codeSize (hn : 2^32 ≤ N) (ha : 0 < a) : ticks a ≤ 2^(a*precision N) := by
  have hp : 32 < precision N := by
    by_contra! h
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h
    omega
  calc
    ticks a ≤ 2^9*(a+1)^3 := by
      unfold ticks
      ring_nf
      omega
    _ ≤ 2^9*(2^a)^3 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=a)) _)
    _ = 2^(9+a*3) := by rw [pow_add,pow_mul]
    _ ≤ 2^(a*precision N) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith only [ha,hp])

theorem signedProduct (ht : DigitTable m b off M)
    (hs : ProductState b off (x:Word w) (y:Word w) (s 2) s)
    (hk : w ≤ b*count a) (hw : R+1 < w) (hxy : Width.Small R (x*y)) :
    ∃ t, Run m (multiplyCode a) s M t M (multiplyCode a).len ∧
      decode (t 2) = x*y ∧ t 0 = s 0 ∧ t 1 = s 1 ∧ t 5 = s 5 ∧ t 6 = s 6 ∧ t 7 = s 7 := by
  obtain ⟨t,hr,hu⟩ := multiplySpec ht hs hk
  refine ⟨t,hr,?_,hu.first.trans hs.first.symm,hu.second.trans hs.second.symm,
    Fin.ext (hu.mask.trans hs.mask.symm),Fin.ext (hu.shift.trans hs.shift.symm),
    Fin.ext (hu.base.trans hs.base.symm)⟩
  rw [hu.acc,← Int.cast_mul,decoded hxy hw]

theorem constantProduct (hn : 2^32 ≤ N) (ha : 0 < a) (hm : N ≤ m)
    (he : w = a*precision N) (hb : b = digitBits N)
    (ht : DigitTable m b off M)
    (hs : ProductState b off (x:Word w) (y:Word w) (s 2) s)
    (hw : R+1 < w) (hxy : Width.Small R (x*y)) :
    Fits (multiplyCode a).program N w m ∧
    ∃ t cost, Runs (multiplyCode a).program m (⟨0,s,M⟩ : State w)
      ⟨(multiplyCode a).len,t,M⟩ (ticks a) cost ∧ cost ≤ 6*w*ticks a ∧ decode (t 2) = x*y := by
  have hh : N+2 ≤ 2^w := by
    rw [he]
    exact (Nat.le_pow_clog (by decide : 1 < 2) (N+2)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ ha))
  have hk : w ≤ b*count a := by rw [he,hb]; exact (sizes hn ha).2.2.2.1
  obtain ⟨t,hr,hv,_⟩ := signedProduct ht hs hk hw hxy
  obtain ⟨c,hc,hcost⟩ := hr.finish (by omega) (by omega)
  rw [ticksEq] at hc hcost
  refine ⟨Code.fits hm (by omega) ht.fits ?_,t,c,hc,hcost,hv⟩
  rw [Nat.lt_iff_add_one_le,ticksEq,he]
  exact codeSize hn ha

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
