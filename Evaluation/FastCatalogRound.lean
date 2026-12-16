import FastCatalogBits
import FastCatalogPrecision
namespace Rectangles.Analysis.Digits.Fast.Catalogue
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}


def encodeQ (b : ℕ) (f : Fraction) : VecZ :=
  let g := Interp.canonical f
  (nearest (g.re*2^b) g.den, nearest (g.im*2^b) g.den)

theorem encodeQEq (b : ℕ) (f : Fraction) : encodeQ b f = encode b (Series.val f) := by
  obtain ⟨hd,he⟩ := Interp.canonicalSpec f
  rw [← he]
  simp only [encodeQ,nearestEq _ _ hd,encode,Series.val,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,div_mul_eq_mul_div]

def invert (f : Fraction) := Series.ratioZ (f.den,0) (f.re,f.im)

theorem invertEq (f : Fraction) : Series.val (invert f) = (Series.val f)⁻¹ := by
  rw [invert, Series.ratioZEq, Interp.valEq, Center.scaleCast, inv_div,
    pow_zero,div_one,show asC (f.den,0) = (f.den:ℂ) by apply Complex.ext <;> simp [asC]]

def rounded (n N G : ℕ) (f : Fraction) :=
  let b := normBits ((2*Short.radius N)^n*G) f
  dyadic b (encodeQ b (invert f))

theorem roundedEq (N G : ℕ) (f : Fraction) :
    Series.val (rounded orders N G f) = Nodal.reciprocal (growthR N) G (Series.val f) := by
  have hr : (Short.radius N:ℝ) = growthR N := Line.radEq N
  simp only [rounded,dyadicEq,encodeQEq,invertEq,normBitsEq,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_pow,hr,mul_assoc,Nodal.reciprocal,Nodal.needBits]
  rfl


theorem weightEq (q : ℕ) (e : Fin 2) :
    (weight orders q e:ℝ) = Nodal.mass (Nodal.inversePoly (e.val+1)) q + 1 := by
  rw [weight,Fin.sum_ofFn,Nat.cast_add,Nat.cast_one,Nat.cast_sum,Nodal.mass,
    ← Fin.sum_univ_eq_sum_range]
  simp only [← Fields.inverseEq, Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]

