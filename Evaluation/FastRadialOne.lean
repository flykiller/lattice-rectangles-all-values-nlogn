import FastRadialBank
namespace Rectangles.Analysis.Digits.Fast.RadialNode
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
open NodeEval Direct _root_.Rectangles.Analysis.Tree
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k : ℕ} {w p : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources
  LeafBank.material Box.model Regular.samples
def need (N c : ℕ) := Single.needed N (Single.bits N.sqrt c)+extra 3+2

def cache (N c : ℕ) := Single.makeColumn (N.sqrt+1) (need N c) (Radial.direct N)

def directWave (N s m i J : ℕ) := mul (Digits.Cached.save J (Radial.direct N i)) (Digits.phase m ((s*i)%m))

theorem directWaveGood (hn : 2^32 ≤ N) (hm : 0 < m) (s i J : ℕ) (hi : i ≤ N.sqrt) :
    Good (directWave N s m i J) (Complex.exp (Line.rawPhase N ((s:ℝ)/m) i)) := by
  have hg := Radial.directGood (by omega : 2 ≤ N) (Radial.indexLt hn hi)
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
  exact (Digits.Cached.saveGood hg J).product (goodPhase hm _)

def useWave (N s m b i J : ℕ) (V : Array VecZ) :=
  let t := Single.needed N b
  let f := Single.frozen J (V.getD i 0)
  (mul f (Digits.phase m ((s*i)%m))).eval t

def directSingle (N s m b i J : ℕ) (V : Array VecZ) (w : Bool) : VecZ :=
  if i = 0 then 0 else
    (Single.kernelAt N w (Single.frozen (Single.needed N b) (useWave N s m b i J V))).eval b

theorem useEq (N s m c i : ℕ) (hi : i ≤ N.sqrt) :
    useWave N s m (Single.bits i c) i (need N c) (cache N c) =
    (directWave N s m i (need N c)).eval (Single.needed N (Single.bits i c)) := by
  have he : extra (i+1) ≤ extra (N.sqrt+1) := by
    unfold extra
    exact Nat.clog_mono_right 2 (by omega)
  have ht : Single.needed N (Single.bits i c)+extra 3+2 ≤ need N c := by
    unfold need Single.bits Single.needed
    dsimp only
    omega
  rw [useWave,cache,Single.columnEq _ _ _ (Nat.lt_succ_of_le hi)]
  simp only [directWave,Digits.Cached.save,Digits.Cached.stored,Single.frozen,mul,
    Radial.direct,Digits.phase,show 1+1+1=(3:ℕ) by decide,ite_eq_left ht]

theorem directError (hn : 2^32 ≤ N) (hm : 0 < m) (s c i : ℕ) (hi : i ≤ N.sqrt) (w : Bool) :
    ‖unpack (Single.bits i c) (directSingle N s m (Single.bits i c) i (need N c) (cache N c) w) - Nodal.source N ((s:ℝ)/m) w i‖ ≤ stepSize (Single.bits i c) := by
  let z := Complex.exp (Line.rawPhase N ((s:ℝ)/m) i)
  have he : ‖z‖ = boosted N ^ i := by
    have hu : ‖Complex.exp (Line.rawPhase N 0 i)‖ = ‖safePoint N 0 ^ i‖ := by
      rw [← Nodal.phaseEq _ _ _ 0,← Line.phaseEq _ _ _ 0,Nodal.phaseAt,Line.phaseAt]
      simp [Nodal.turns,turns]
    rw [norm_pow,(Digits.pointNorm (by omega : 2 ≤ N) 0).1] at hu
    rw [← hu]
    simp [z,Complex.norm_exp,Line.rawPhase]
  rw [directSingle,Nodal.source,Line.kernel]
  split
  · rename_i h; subst i; cases w <;> simp [Line.rawPhase,geom,moment,unpackZero,small]
  · rename_i h
    have hj : 0 < i := Nat.pos_of_ne_zero h
    have hv : ‖z‖ < 1 := he.trans_lt (pow_lt_one₀ (by rw [← (Digits.pointNorm (by omega : 2 ≤ N) 0).1]; positivity)
      (Digits.pointNorm (by omega : 2 ≤ N) 0).2 hj.ne')
    have hx : z ≠ 1 := by intro hf; rw [hf,norm_one] at hv; exact hv.false
    have hc : ‖(1-z)⁻¹‖ ≤ ((2*N:ℕ):ℝ) := by
      have hr : 1-boosted N^i ≤ ‖1-z‖ := by
        simpa only [norm_one,he] using norm_sub_norm_le (1:ℂ) z
      rw [norm_inv,Nat.cast_mul,Nat.cast_ofNat]
      rw [he] at hv
      exact (inv_anti₀ (sub_pos.mpr hv) hr).trans (capSize (by omega) hj).2
    rw [useEq N s m c i hi,Single.frozenEq _ _ _ (directWave N s m i (need N c)) rfl]
    have hg := (Digits.Cached.saveGood (directWaveGood hn hm s i (need N c) hi)
      (Single.needed N (Single.bits i c))).kernel hx hc
    cases w
    · exact hg.1.accurate _
    · exact hg.2.accurate _

def directOne (V : Array VecZ) (N s m b i : ℕ) (w p : Bool) :=
  Parts.timesQ (Interp.weight N p i).out (Parts.dyadic (Single.bits i b)
    (directSingle N s m (Single.bits i b) i (need N b) V w))

theorem directOneError (hn : 2^32 ≤ N) (hm : 0 < m) (s b i : ℕ) (hi : i ≤ N.sqrt) (w p : Bool) :
    ‖Series.val (directOne (cache N b) N s m b i w p) - Nodal.targetRow N ((s:ℝ)/m) w p i‖ ≤ stepSize b/4 := by
  have hw : ‖wt N p i‖ ≤ (↑(i+1:ℕ):ℝ) := by
    refine (Series.coefficientGood (by omega : 2 ≤ N) p i).bounded.trans ?_
    apply Nat.cast_le.mpr
    cases p <;> simp [Series.coefficient,divide,mul,num,inv]
  rw [directOne,Parts.timesQEq,Single.weightEq,Parts.dyadicEq,Nodal.targetRow,← mul_sub,norm_mul]
  exact (mul_le_mul hw (directError hn hm s b i hi w) (norm_nonneg _) (Nat.cast_nonneg _)).trans
    (extraStep b (i+1))
