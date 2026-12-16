import FastCatalogRound
namespace Rectangles.Analysis.Digits.Fast.Catalogue
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}


open Build

def coord (b : ℕ) (x : ℤ) := dyadic b (x,0)

theorem coordEq (b : ℕ) (x : ℤ) : Series.val (coord b x) = (((x:ℝ)/(2^b:ℕ):ℝ):ℂ) := by
  rw [coord,dyadicEq,Center.scaleCast,show asC (x,0) = (x:ℂ) by
    apply Complex.ext <;> simp [asC]]
  simp

def value (N : ℕ) (z : Shape) (k : Key) (x : VecZ) :=
  plus (plus (dyadic (Box.bits N) k.1)
    (timesQ (dyadic (Box.bits N) k.2) (coord z.2 x.2))) (coord z.1 x.1)

theorem valueEq (N : ℕ) (z : Shape) (k : Key) (x : VecZ) :
    Series.val (value N z k x) = (Build.frame N z k).w x := by
  have he (v : VecZ) : unpack (Box.bits N) v = unpackZ N v := by
    simp [unpack,unpackZ,Words.stepEq,show Box.bits N = Words.digits N from rfl,div_eq_mul_inv]
  simp only [value,plusEq,timesQEq,coordEq,dyadicEq,he,Build.frame,makeFrame,formZ,
    twoZ,oneZ,firstZ,secondZ,mul_one]

def retained (N : ℕ) (f : Fraction) :=
  let t := Interp.canonical f
  decide (t.den < |t.re| * 512 * (Short.radius N:ℤ)^2)

theorem retainedEq (N : ℕ) (f : Fraction) :
    retained N f = true ↔ reserveZ N < |(Series.val f).re| := by
  let t := Interp.canonical f
  have hd : 0 < t.den := (Interp.canonicalSpec f).1
  have hr : 0 < Short.radius N := pow_pos (by decide) _
  have hr' : (0:ℝ) < Short.radius N := by exact_mod_cast hr
  have hd' : (0:ℝ) < t.den := by exact_mod_cast hd
  rw [← (Interp.canonicalSpec f).2, reserveZ, ← Line.radEq N]
  change decide (t.den < |t.re| * 512 * (Short.radius N:ℤ)^2) = true ↔
    1/(512*(Short.radius N:ℝ)^2) < |(t.re:ℝ)/t.den|
  rw [decide_eq_true_eq, abs_div, abs_of_pos hd', div_lt_div_iff₀ (by positivity) hd',
    one_mul, ← mul_assoc]
  norm_cast

def marked (N : ℕ) (z : Shape) (k : Key) (x : VecZ) := !(retained N (value N z k x))

theorem markEq (N : ℕ) (z : Shape) (k : Key) :
    marked N z k = Nodal.mark (Build.frame N z k) := by
  classical
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [marked,Bool.not_eq_true', ← Bool.not_eq_true,retainedEq,valueEq,
    Nodal.mark,decide_eq_true_eq]
  rfl
