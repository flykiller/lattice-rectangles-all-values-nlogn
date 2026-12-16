import FastCatalogArithmetic
namespace Rectangles.Analysis.Digits.Fast.Catalogue
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}


def ceilRatio (u v : ℕ) := (u+v-1)/v

theorem ceilRatioLe {u v j : ℕ} (hv : 0 < v) : ceilRatio u v ≤ j ↔ u ≤ j*v := by
  rw [ceilRatio, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hv, Nat.succ_mul]
  omega

def preciseBits (u v : ℕ) := (Nat.clog 2 (ceilRatio u v)+1)/2

theorem preciseEq {u v : ℕ} {x : ℝ} (hv : 0 < v) (hx : 0 ≤ x)
    (hs : x^2 * (v:ℝ) = (u:ℝ)) : preciseBits u v = Nat.clog 2 ⌈x⌉₊ := by
  apply eq_of_forall_ge_iff
  intro j
  have two : 1 < (2:ℕ) := by decide
  rw [preciseBits, show ∀ k:ℕ, (k+1)/2 ≤ j ↔ k ≤ 2*j from fun _ => by omega,
    Nat.clog_le_iff_le_pow two, ceilRatioLe hv, Nat.clog_le_iff_le_pow two,
    Nat.ceil_le, ← Nat.cast_le (α:=ℝ), Nat.cast_mul, ← hs, Nat.mul_comm 2 j,
    pow_mul, Nat.cast_pow, mul_le_mul_iff_of_pos_right (by exact_mod_cast hv : (0:ℝ)<v),
    sq_le_sq₀ hx (by positivity)]

def normBits (F : ℕ) (f : Fraction) :=
  let g := Interp.canonical f
  preciseBits (F^2*(g.re^2+g.im^2).toNat) (g.den.toNat^2)

theorem normBitsEq (F : ℕ) (f : Fraction) :
    normBits F f = Nat.clog 2 ⌈(F:ℝ)*‖Series.val f‖⌉₊ := by
  rw [← (Interp.canonicalSpec f).2]
  let g := Interp.canonical f
  have hd : 0 < g.den := (Interp.canonicalSpec f).1
  have hd' : (0:ℝ) < g.den := by exact_mod_cast hd
  have hD : (g.den.toNat:ℝ) = (g.den:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hd.le
  have ha : 0 ≤ g.re^2+g.im^2 := by positivity
  have hA : ((g.re^2+g.im^2).toNat:ℝ) = (g.re:ℝ)^2+(g.im:ℝ)^2 := by
    exact_mod_cast Int.toNat_of_nonneg ha
  change preciseBits (F^2*(g.re^2+g.im^2).toNat) (g.den.toNat^2) = _
  apply preciseEq (pow_pos (by omega) _) (by positivity)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hA, hD, mul_pow,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change ((F:ℝ)^2 * ((g.re/g.den:ℝ)*(g.re/g.den:ℝ)+(g.im/g.den:ℝ)*(g.im/g.den:ℝ))) * _ = _
  field_simp

