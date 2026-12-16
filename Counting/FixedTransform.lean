import FixedCircle
import FixedPrefix
noncomputable section
namespace Rectangles.Analysis.Line.Fixed
open Far Safe Real Finset
open scoped Classical
set_option maxRecDepth 8192
variable {N B n l m i d : ℕ}

def inputBits (N : ℕ) := leafBits N + 3 + Nat.clog 2 (leafM N)
def guardBits (N : ℕ) := 8+2*precision N
def phaseBits (N : ℕ) := inputBits N + guardBits N
def keepBits (N : ℕ) := leafBits N + 1
def ceiling (N : ℕ) := (2:ℝ)^guardBits N

theorem precisions (hn : 2 ≤ N) :
    keepBits N ≤ 19*precision N + 2*precision N/5 + 120 + matrixBits + Nat.clog 2 Nodal.orders ∧
    phaseBits N ≤ 21*precision N + 2*(2*precision N/5) + 130 + matrixBits + Nat.clog 2 Nodal.orders := by
  have hh : Nat.clog 2 N.sqrt ≤ precision N :=
    Nat.clog_mono_right 2 (show N.sqrt ≤ N+2 by have := Nat.sqrt_le_self N; omega)
  have he : Nat.clog 2 (leafM N) = 2*Nat.clog 2 N.sqrt/5 := Nat.clog_pow _ _ (by decide)
  have hu := leafLinear hn
  unfold keepBits phaseBits inputBits guardBits
  omega

theorem pointCap (hn : 2^32 ≤ N) (k : LeafKey) (hf : ¬ poleDigit N k i)
    (w : Bool) (a : Fin Nodal.orders) :
    ‖leafTerm N k w i (Nodal.fixed a)‖ ≤ ceiling N := by
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hr' : 0 < growthR N := by linarith
  have hs : Sep (leafH N) (residual N k i) (leafG N) (8*growthR N) := by
    refine ⟨hPositive _,abs_sub_round _,le_of_not_ge hf,?_⟩
    rw [abs_of_pos (gPositive N),leafG]
    exact le_of_eq (by field_simp; ring)
  refine (termBound hs _ w ((Nodal.inside a).trans (by linarith))).trans ?_
  have hc : (leafH N)⁻¹ ≤ 4*N := by
    unfold leafH
    rw [inv_div,div_one,← radEq]
    have h := (scaleFacts hn).1
    unfold baseScale at h
    exact_mod_cast (show 512*rad N^2 ≤ 4*N by have := Nat.sqrt_le_self N; omega)
  have ha : capF w (leafH N) ≤ 192*(N:ℝ)^2 := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hp := hPositive N
    cases w
    · change 4/leafH N ≤ _
      rw [div_eq_mul_inv]; nlinarith
    · change 12/(leafH N)^2 ≤ _
      rw [div_eq_mul_inv,← inv_pow]
      nlinarith [pow_le_pow_left₀ (by positivity) hc 2]
  rw [ceiling,guardBits,pow_add,mul_comm 2 (precision N),pow_mul]
  have he : (N:ℝ) ≤ (2:ℝ)^precision N := by exact_mod_cast precisionBound N
  exact ha.trans (mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) he 2)
    (by positivity) (by positivity))

theorem phaseBudget (N : ℕ) : ceiling N * stepSize (phaseBits N) = stepSize (inputBits N) := by
  rw [ceiling,stepSize,phaseBits,pow_add,stepSize]
  field_simp

-- The two factors are rounded separately, before the product.
def product (N : ℕ) (z v : ℂ) := quant (inputBits N) z * quant (phaseBits N) v

theorem productError {z v : ℂ} (hz : ‖z‖ ≤ ceiling N) (hv : ‖v‖ = 1) :
    ‖product N z v - z*v‖ ≤ 3*stepSize (inputBits N) := by
  let a := quant (inputBits N) z
  let b := quant (phaseBits N) v
  have hb : ‖b‖ ≤ 2 := by
    rw [← sub_add_cancel b v]
    have he := (norm_add_le (b-v) v).trans
      (add_le_add ((quantBound _ _).trans (stepSmall _)) hv.le)
    exact he.trans_eq (by norm_num)
  rw [show product N z v - z*v = (a-z)*b+z*(b-v) by change a*b-_ = _; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (quantBound _ _) hb (norm_nonneg _) (by unfold stepSize; positivity))
    (mul_le_mul hz (quantBound _ _) (norm_nonneg _) (by unfold ceiling; positivity))).trans_eq
      (by rw [phaseBudget]; ring)

def harmonic (N : ℕ) (k : LeafKey) (w : Bool) (i d : ℕ) :=
  average fun a => product N (leafTerm N k w i (Nodal.fixed a)) (phaseWeight d a)

theorem harmonicError (hn : 2^32 ≤ N) (k : LeafKey) (hf : ¬ poleDigit N k i)
    (w : Bool) (hd : d < Nodal.orders) :
    ‖harmonic N k w i d - (Nodal.leafPoly N k w i).coeff d‖ ≤ 3*stepSize (inputBits N) := by
  rw [Nodal.leafPoly,← componentEq _ hd]
  exact avgError (fun a => productError (pointCap hn k hf w a) (unitPhase _ _))

theorem harmonicCap (hn : 2^32 ≤ N) (k : LeafKey) (hf : ¬ poleDigit N k i)
    (w : Bool) (hd : d < Nodal.orders) :
    ‖(Nodal.leafPoly N k w i).coeff d‖ ≤ ceiling N := by
  rw [Nodal.leafPoly,← componentEq _ hd]
  exact componentBound (pointCap hn k hf w) _

def mult (_N i : ℕ) (p : Bool) : ℂ := if p then i else 1
theorem multCap (hi : i ≤ leafM N) (p : Bool) : ‖mult N i p‖ ≤ leafM N := by
  cases p
  · rw [mult,ite_eq_right (by decide),norm_one]
    exact_mod_cast (show 1 ≤ leafM N from (balanced N).pos)
  · rw [mult,ite_eq_left rfl,Complex.norm_natCast]
    exact_mod_cast hi

def cell (N : ℕ) (k : LeafKey) (w p : Bool) (d j i : ℕ) :=
  if poleDigit N k i then (0:ℂ) else
    mult N i p * harmonic N k w i d * (rel N i:ℂ)^(d-j)

theorem attenuate (hi : i ≤ leafM N) (a : ℕ) : ‖(rel N i:ℂ)^a‖ ≤ 1 := by
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (relRange hi).1]
  exact pow_le_one₀ (relRange hi).1 (relRange hi).2

theorem scaledBudget (N : ℕ) :
    (leafM N:ℝ)*(3*stepSize (inputBits N)) ≤ stepSize (keepBits N) := by
  have hk : (leafM N:ℝ) ≤ 2^Nat.clog 2 (leafM N) := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) (leafM N))
  refine (mul_le_mul hk (show 3*stepSize (inputBits N) ≤ 4*stepSize (inputBits N) from
    mul_le_mul_of_nonneg_right (by norm_num) (by unfold stepSize; positivity))
      (by unfold stepSize; positivity) (by positivity)).trans_eq ?_
  unfold stepSize inputBits keepBits
  rw [pow_add,pow_add,pow_add]
  field_simp
  ring

theorem cellError (hn : 2^32 ≤ N) (hi : i ≤ leafM N) (k : LeafKey) (w p : Bool)
    (hd : d < Nodal.orders) (j : ℕ) :
    ‖cell N k w p d j i - Nodal.leafCell N k w p d j i‖ ≤ stepSize (keepBits N) := by
  rw [cell,Nodal.leafCell]
  split
  · rw [sub_self,norm_zero]; unfold stepSize; positivity
  · rename_i hf
    rw [mult,← mul_sub_right_distrib,← mul_sub,norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (attenuate hi _)).trans
      ((mul_le_mul (multCap hi p) (harmonicError hn k hf w hd) (norm_nonneg _)
        (by positivity)).trans (scaledBudget N))

end Rectangles.Analysis.Line.Fixed
