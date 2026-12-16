import FastSingleCore
import FastPacketBound

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed _root_.Rectangles.Analysis.Safe Level
open TransferWidth (Fr)
variable {N k i n L : ℕ}

theorem savedKernel (hn : 2 ≤ N) (s H : ℕ) (hj : 0 < i) (w : Bool) :
    let t := Digits.Cached.save H (Single.exactPoint N s i)
    Good (Single.kernelAt N w t)
      (if w then moment (safePoint N s^i) else geom (safePoint N s^i)) := by
  obtain ⟨he,hu⟩ := Digits.pointNorm hn s
  have hp := pow_lt_one₀ (norm_nonneg _) (he.trans_lt hu) hj.ne'
  have hv : ‖safePoint N s^i‖ < 1 := by rwa [norm_pow]
  have hx : safePoint N s^i ≠ 1 := by intro hf; rw [hf,norm_one] at hv; exact hv.false
  have hc : ‖(1-safePoint N s^i)⁻¹‖ ≤ ((2*N:ℕ):ℝ) := by
    have hr : 1-boosted N^i ≤ ‖1-safePoint N s^i‖ := by
      simpa only [norm_one,norm_pow,he] using norm_sub_norm_le (1:ℂ) (safePoint N s^i)
    rw [norm_inv,Nat.cast_mul,Nat.cast_ofNat]
    rw [he] at hp
    exact (inv_anti₀ (sub_pos.mpr hp) hr).trans (capSize hn hj).2
  have hg := (Digits.Cached.saveGood (Single.pointValid hn s i) H).kernel hx hc
  cases w
  · exact hg.1
  · exact hg.2

theorem scalarQuery (hn : 2 ≤ N) (s b : ℕ) (hi : i ≤ k) (w : Bool) :
    Bounded (2*precision N+3+b)
      (Single.query N s b i w (Single.build N k (Single.needed N b))) := by
  rw [Single.query]
  split
  · exact ⟨scalarZero _,scalarZero _⟩
  · rename_i h
    dsimp only
    rw [Single.readEq _ _ _ hi, Single.frozenEq _ _ _ (Single.exactPoint N s i) rfl]
    apply unpackBound
    have hg := savedKernel hn s (Single.needed N b) (Nat.pos_of_ne_zero h) w
    have ht : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
    have hq : 2*N ≤ 2^(precision N+1) := by rw [pow_succ]; omega
    have hb : (Single.kernelAt N w (Digits.Cached.save (Single.needed N b)
        (Single.exactPoint N s i))).bound ≤ 2^(2*precision N+2) := by
      cases w
      · change 1*(2*N) ≤ _
        rw [one_mul]
        exact hq.trans (Nat.pow_le_pow_right (by decide) (by omega))
      · change 1*(2*N)*(2*N) ≤ _
        rw [one_mul,show 2*precision N+2 = precision N+1+(precision N+1) by omega,pow_add]
        exact Nat.mul_le_mul hq hq
    refine (hg.approxNorm b).trans ?_
    have ht' := Nat.one_le_two_pow (n:=2*precision N+2)
    rw [show 2*precision N+3 = (2*precision N+2)+1 by omega, pow_succ]
    norm_cast
    omega

theorem scalarTerm (hn : 2 ≤ N) (s c : ℕ) (hi : i ≤ N.sqrt) (w p : Bool) :
    let b := Single.bits N.sqrt c
    let T := Single.build N N.sqrt (Single.needed N b)
    Fr (4*precision N+c+9) (Single.term N s N.sqrt c i w p T) := by
  intro b T
  have hp := sqrtFits (N:=N) le_rfl
  have hw : Fits (precision N) (Interp.weight N p i) := by
    cases p
    · exact rational Nat.one_le_two_pow Nat.one_le_two_pow (by decide)
    · exact rational (hi.trans hp) hp (Nat.sqrt_pos.mpr (by omega))
  have he : b ≤ c+precision N+3 := by
    have ht : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
    have hs := Nat.sqrt_le_self N
    have hh := extraBound (show N.sqrt+1 ≤ 2^precision N by omega)
    unfold b Single.bits
    omega
  have hu := scalarQuery hn s b hi w
  have hh := opFits .product hw (exactScaled (b:=b) (by omega) hu)
  exact hh.frac.up (by omega)

#print axioms scalarQuery
#print axioms scalarTerm
end Rectangles.Analysis.Digits.Fast.RegularCount
