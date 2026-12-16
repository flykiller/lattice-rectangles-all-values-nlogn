import FastEvalLeaf
namespace Rectangles.Analysis.Digits.Fast.NodeEval
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b l r i m a d : ℕ} {w p : Bool}

def waveQ (N s m i : ℕ) := mul (Single.radial N i) (Digits.phase m ((s*i)%m))

theorem waveQGood (hn : 2 ≤ N) (hm : 0 < m) (s i : ℕ) :
    Good (waveQ N s m i) (Complex.exp (Line.rawPhase N ((s:ℝ)/m) i)) := by
  have hx : ‖safePoint N 0‖ ≤ 1 := ((Digits.pointNorm hn 0).1.trans_lt (Digits.pointNorm hn 0).2).le
  have hg : Good (Single.radial N i) (safePoint N 0 ^ i) := by
    refine ⟨?_,(Digits.Cached.binaryGood (Digits.pointGood hn 0) hx i).accurate⟩
    rw [norm_pow]
    simpa only [Single.radial,Nat.cast_one] using pow_le_one₀ (norm_nonneg _) hx (n:=i)
  have he : Complex.exp (Line.rawPhase N 0 i) = safePoint N 0 ^ i := by
    rw [← Nodal.phaseEq _ _ _ 0,← Line.phaseEq _ _ _ 0,Nodal.phaseAt,Line.phaseAt]
    simp [Nodal.turns,turns]
  have hu : Complex.exp (Line.rawPhase N ((s:ℝ)/m) i) =
      safePoint N 0 ^ i * root m ^ ((s*i)%m) := by
    rw [LeafBank.reduceRoot hm,← he,root,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    unfold Line.rawPhase
    push_cast
    ring
  rw [hu]
  exact hg.product (goodPhase hm _)

def singleQ (N s m b i : ℕ) (w : Bool) : VecZ :=
  if i = 0 then 0 else (Single.kernelAt N w (waveQ N s m i)).eval b

theorem singleError (hn : 2 ≤ N) (hm : 0 < m) (s b i : ℕ) (w : Bool) :
    ‖unpack b (singleQ N s m b i w) - Nodal.source N ((s:ℝ)/m) w i‖ ≤ stepSize b := by
  let z := Complex.exp (Line.rawPhase N ((s:ℝ)/m) i)
  have he : ‖z‖ = boosted N ^ i := by
    have hu : ‖Complex.exp (Line.rawPhase N 0 i)‖ = ‖safePoint N 0 ^ i‖ := by
      rw [← Nodal.phaseEq _ _ _ 0,← Line.phaseEq _ _ _ 0,Nodal.phaseAt,Line.phaseAt]
      simp [Nodal.turns,turns]
    rw [norm_pow,(Digits.pointNorm hn 0).1] at hu
    rw [← hu]
    simp [z,Complex.norm_exp,Line.rawPhase]
  rw [singleQ,Nodal.source,Line.kernel]
  split
  · rename_i h; subst i; cases w <;> simp [Line.rawPhase,geom,moment,unpackZero,small]
  · rename_i h
    have hj : 0 < i := Nat.pos_of_ne_zero h
    have hv : ‖z‖ < 1 := he.trans_lt (pow_lt_one₀ (by rw [← (Digits.pointNorm hn 0).1]; positivity)
      (Digits.pointNorm hn 0).2 hj.ne')
    have hx : z ≠ 1 := by intro hf; rw [hf,norm_one] at hv; exact hv.false
    have hc : ‖(1-z)⁻¹‖ ≤ ((2*N:ℕ):ℝ) := by
      have hr : 1-boosted N^i ≤ ‖1-z‖ := by
        simpa only [norm_one,he] using norm_sub_norm_le (1:ℂ) z
      rw [norm_inv,Nat.cast_mul,Nat.cast_ofNat]
      rw [he] at hv
      exact (inv_anti₀ (sub_pos.mpr hv) hr).trans (capSize hn hj).2
    have hg := (waveQGood hn hm s i).kernel hx hc
    cases w
    · exact hg.1.accurate _
    · exact hg.2.accurate _

def oneQ (N s m b i : ℕ) (w p : Bool) :=
  Parts.timesQ (Interp.weight N p i).out (Parts.dyadic (Single.bits i b)
    (singleQ N s m (Single.bits i b) i w))

theorem oneError (hn : 2 ≤ N) (hm : 0 < m) (s b i : ℕ) (w p : Bool) :
    ‖Series.val (oneQ N s m b i w p) - Nodal.targetRow N ((s:ℝ)/m) w p i‖ ≤ stepSize b/4 := by
  have hw : ‖wt N p i‖ ≤ (↑(i+1:ℕ):ℝ) := by
    refine (Series.coefficientGood hn p i).bounded.trans ?_
    apply Nat.cast_le.mpr
    cases p <;> simp [Series.coefficient,divide,mul,num,inv]
  rw [oneQ,Parts.timesQEq,Single.weightEq,Parts.dyadicEq,Nodal.targetRow,← mul_sub,norm_mul]
  exact (mul_le_mul hw (singleError hn hm s _ i w) (norm_nonneg _) (Nat.cast_nonneg _)).trans
    (extraStep b (i+1))

