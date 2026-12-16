import FastLeafCacheWidth
import LeafHeightWave
import FastEvalSpec
import FastTapeGenAll
import FixedWidth
import RoundSigned
namespace Rectangles.Analysis.Digits.Fast.WidthProof
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k j : ℕ} {w p : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

attribute [local irreducible] LeafBank.material LeafBank.values LeafBank.stored RegData.vector
theorem triangle {z x : ℂ} {a b : ℝ} (h : ‖z-x‖ ≤ a) (g : ‖x‖ ≤ b) : ‖z‖ ≤ a+b := by
  have hh := (norm_add_le (z-x) x).trans (add_le_add h g)
  rwa [sub_add_cancel] at hh

theorem inputFits (hN : 2^32 ≤ N) (key : LeafKey) (w : Bool)
    (hf : ¬poleDigit N key i) (a : Fin orders) :
    Fixed.fits (phaseBits N+3) (LeafBank.values N w key i a.val) := by
  have hh := triangle (LeafBank.sourceError key w hf a) (pointCap hN key hf w a)
  have hs : stepSize (inputBits N) ≤ Fixed.ceiling N :=
    (stepSmall _).trans (one_le_pow₀ (by norm_num))
  apply ZTransform.signedCap (B:=inputBits N) (c:=Fixed.guardBits N+1) _ (by unfold phaseBits; omega)
  rw [pow_succ]
  exact hh.trans ((add_le_add hs (le_refl _)).trans_eq (by unfold Fixed.ceiling; ring))

open Tensor (Cap)
theorem scaleSmall {u : Code} {z : ℂ} (h : Good u z) (hz : ‖z‖ ≤ 30) :
    LeafBank.scaleDepth u ≤ 6 := by
  have ht := triangle (h.accurate 0) hz
  have hh (a : ℤ) (ha : |(a:ℝ) / 2^0| ≤ ‖unpack 0 (u.eval 0)‖) : a.natAbs ≤ 31 := by
    have hu := ha.trans ht
    norm_num [stepSize] at hu
    have : |a| ≤ (31:ℤ) := by exact_mod_cast hu
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  have hx := hh _ (Complex.abs_re_le_norm (unpack 0 (u.eval 0)))
  have hy := hh _ (Complex.abs_im_le_norm (unpack 0 (u.eval 0)))
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  omega

theorem expSize {u : Code} (hk : LeafBank.scaleDepth u ≤ 6) :
    Cap (LeafBank.expCode u).bound 4096 := by
  have step (x : Code) (hx : Cap x.bound 64) (n : ℕ) :
      Cap (LeafBank.repeatSquare x n).bound (64*2^n) := by
    induction n with
    | zero => simpa [LeafBank.repeatSquare] using hx
    | succ n ih =>
      rw [LeafBank.repeatSquare,pow_succ,← mul_assoc,mul_two]
      exact ih.times ih
  unfold LeafBank.expCode
  dsimp only
  apply (step _ (by change 2^64*1 ≤ (2:ℕ)^64; rw [mul_one]) _).enlarge
  exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by decide) hk)

theorem leafDepth {u : LeafKey} (hn : 2^32 ≤ N) (hu : u ∈ leafKeys N)
    (hi : i ≤ leafM N) (a : Fin orders) :
    LeafBank.scaleDepth (LeafBank.position orders N u i a.val) ≤ 6 := by
  apply scaleSmall (LeafBank.positionGood N u i a)
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hg : leafG N ≤ 1/8192 := by
    unfold leafG leafH
    rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    nlinarith only [one_le_pow₀ (n:=3) hr]
  have hd : leafD N ≤ 1/16384 := by unfold leafD; linarith
  have bound (z : ℤ) (hz : z ∈ axisZ 16385) : |(z:ℝ)*leafD N| ≤ 2 := by
    have hz' : |(z:ℝ)| ≤ 16385 := by
      exact_mod_cast (show |z| ≤ (16385:ℤ) from abs_le.mpr (mem_Icc.mp hz))
    rw [abs_mul,abs_of_pos (show 0 < leafD N from half_pos (gPositive N))]
    exact (mul_le_mul hz' hd (half_pos (gPositive N)).le (by norm_num)).trans (by norm_num)
  have hx := Rectangles.LeafHeight.imagBounds hn hu
  have hy : |(basePoint N u i).im| ≤ 4 := by
    simp only [basePoint,leafUnpack,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      mul_zero,zero_add]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul _ (rel N i),abs_of_nonneg (relRange hi).1]
    exact (add_le_add (bound _ hx.1) (mul_le_mul (bound _ hx.2) (relRange hi).2
      (relRange hi).1 (by norm_num))).trans (by norm_num)
  have hq : |Line.residual N u i| ≤ 1/2 := abs_sub_round _
  rw [norm_mul,Complex.norm_I,mul_one,Far.arg]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos]
  have hz : ‖(Line.residual N u i:ℂ) + (leafG N:ℂ)*Nodal.fixed a‖ ≤ 1 := by
    refine (norm_add_le ..).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (gPositive N)]
    linarith only [hq,hg,mul_le_of_le_one_right (gPositive N).le (Nodal.inside a)]
  linarith only [Real.pi_lt_four,mul_le_mul_of_nonneg_left hz Real.pi_pos.le,
    mul_le_mul_of_nonneg_left hy Real.pi_pos.le]

theorem regDepth (N : ℕ) (i : Fin orders) :
    LeafBank.scaleDepth (RegData.point orders N i.val) ≤ 6 := by
  apply scaleSmall (RegData.pointGood N i)
  rw [RegData.nodeNorm]
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem phaseFits (N d : ℕ) (a : Fin orders) :
    Fixed.fits (phaseBits N+3)
      (LeafBank.readPhase orders (LeafBank.phases orders (phaseBits N)) d a) := by
  rw [LeafBank.readPhaseEq,phaseDigits]
  apply ZTransform.signedCap (B:=phaseBits N) (c:=1) _ (by omega)
  have hh := triangle (encodeBound (phaseBits N) (phaseWeight d a)) (unitPhase d a).le
  exact hh.trans ((add_le_add (stepSmall _) le_rfl).trans_eq (by norm_num))

theorem sampleWidth (N : ℕ) :
    Regular.sampleBits N ≤ (1+precision N)*orders + Nat.clog 2 orders := by
  rw [← Catalogue.sampleWidthEq,Catalogue.sampleWidth]
  apply CyclicRow.Width.clogCap
  have hh : Cap ((2*Short.radius N)^orders) ((1+precision N)*orders) := by
    unfold Cap
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Tensor.capTwo.times (CyclicRow.Width.radiusCap N)) _
  exact hh.times (Nat.le_pow_clog (by decide : 1 < 2) orders)

