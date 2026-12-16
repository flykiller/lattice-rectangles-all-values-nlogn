import FastCyclicCert
namespace Rectangles.Analysis.Digits.Fast.CyclicRow
open Line Line.Fixed Safe Far Finset 
open Nodal (orders)
open scoped ComplexConjugate IntermediateField
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
variable {N n i j k d b m a : ℕ}

variable {u v : Code} {x y : ℝ}

def Exact (n : ℕ) (u : Code) (x : ℝ) := Cert n u (x:ℂ)

theorem natural (n a : ℕ) : Exact n (num a) (a:ℝ) := by
  simpa only [Exact,Complex.ofReal_natCast] using certNum n a
theorem integral (n : ℕ) (a : ℤ) : Exact n (intCode a) (a:ℝ) := by
  simpa only [Exact,Complex.ofReal_intCast] using certInt n a

theorem Exact.plus (h : Exact n u x) (g : Exact n v y) : Exact n (add u v) (x+y) := by
  rw [Exact,Complex.ofReal_add]
  exact Cert.plus h g
theorem Exact.minus (h : Exact n u x) (g : Exact n v y) : Exact n (sub u v) (x-y) := by
  rw [Exact,Complex.ofReal_sub]
  exact Cert.minus h g
theorem Exact.times (h : Exact n u x) (g : Exact n v y) : Exact n (mul u v) (x*y) := by
  rw [Exact,Complex.ofReal_mul]
  exact Cert.times h g

def sq (u : Code) := mul u u
theorem Exact.sqEq (h : Exact n u x) : Exact n (sq u) (x^2) := by
  rw [sq,pow_two]
  exact h.times h

def cosine (n i : ℕ) := add (phase n i) (phase n (n-i))
def sine (n i : ℕ) := mul imag (sub (phase n (n-i)) (phase n i))

theorem back (h : i < n) : root n ^ (n-i) = conj (root n ^ i) := by
  have hn := Nat.zero_lt_of_lt h
  have h1 := (primitiveRoot hn).norm'_eq_one hn.ne'
  have he : root n ^ i * conj (root n ^ i) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,h1]
    simp
  apply mul_left_cancel₀ (pow_ne_zero i ((primitiveRoot hn).ne_zero hn.ne'))
  rw [← pow_add,Nat.add_sub_of_le h.le,(primitiveRoot hn).pow_eq_one,he]

theorem cosineEq (h : i < n) : Exact n (cosine n i) (2*(root n ^ i).re) := by
  have hn := Nat.zero_lt_of_lt h
  have he := (certPhase hn i).plus (certPhase hn (n-i))
  rw [back h,Complex.add_conj] at he
  exact he

theorem sineEq (h : i < n) : Exact n (sine n i) (2*(root n ^ i).im) := by
  have hn := Nat.zero_lt_of_lt h
  have he := (certI hn).times ((certPhase hn (n-i)).minus (certPhase hn i))
  rw [back h,← neg_sub,Complex.sub_conj,show ∀ z : ℂ, Complex.I * -(z*Complex.I) = z by
    intro z; linear_combination -z * Complex.I_mul_I] at he
  exact he

