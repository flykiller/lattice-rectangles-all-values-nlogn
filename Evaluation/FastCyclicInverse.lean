import FastCyclicPoint
import FastCatalogArithmetic
namespace Rectangles.Analysis.Digits.Fast.CyclicRow
open Line Line.Fixed Safe Far Finset 
open Nodal (orders)
open scoped ComplexConjugate IntermediateField
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
variable {N n i j k d b m a : ℕ}

variable {u : PairZ} {z : ℂ}

def invert (n d b : ℕ) (u : PairZ) : VecZ :=
  let v := mag u
  let c := num (d*2^b)
  (nearest n (mul u.1 c) v (16*2^b),nearest n (mul (sub (num 0) u.2) c) v (16*2^b))

theorem invertEq (hn : 0 < n) (hd : 0 < d) (hu : Rep n d u z)
    (hz : 1/16 ≤ ‖z‖) (b : ℕ) : invert n d b u = encode b z⁻¹ := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hq : 0 < ‖z‖ := by linarith
  have hv : 0 < (‖z‖*(d:ℝ))^2 := by positivity
  have hi : ‖z⁻¹‖ ≤ 16 := by
    rw [norm_inv,inv_le_comm₀ hq (by norm_num),← one_div]; exact hz
  have hs (x : ℝ) (hx : |x| ≤ ‖z⁻¹‖) : |x*2^b| ≤ ((16*2^b:ℕ):ℝ) := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^b)]
    push_cast
    exact mul_le_mul_of_nonneg_right (hx.trans hi) (by positivity)
  have he : z.re*d * ((d*2^b:ℕ):ℝ) / (‖z‖*(d:ℝ))^2 = (z⁻¹).re * 2^b := by
    rw [Complex.inv_re,Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
  have hf : ((↑(0:ℕ):ℝ)-z.im*d) * ((d*2^b:ℕ):ℝ) / (‖z‖*(d:ℝ))^2 = (z⁻¹).im * 2^b := by
    rw [Complex.inv_im,Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
    ring
  rw [invert,encode]
  rw [nearestEq hn (hu.re.times (natural n _)) hu.magEq hv _ (by
        rw [he]; exact hs _ (Complex.abs_re_le_norm _)),he,
    nearestEq hn (((natural n 0).minus hu.im).times (natural n _)) hu.magEq hv _ (by
        rw [hf]; exact hs _ (Complex.abs_im_le_norm _)),hf]

def factor (n N : ℕ) := (2*Short.radius N)^n*(2*n)
def reciprocal (n N d : ℕ) (u : PairZ) :=
  let b := bits n d (mul (num (factor n N ^ 2)) (mag u))
  Parts.dyadic b (invert n d b u)

theorem reciprocalEq (N : ℕ) (hd : 0 < d) (hu : Rep orders d u z) (hz : 1/16 ≤ ‖z‖) :
    Series.val (reciprocal orders N d u) = Nodal.reciprocal (growthR N) (2*orders) z := by
  have hx : Exact orders (mul (num (factor orders N ^ 2)) (mag u))
      ((((factor orders N:ℝ)*‖z‖)*d)^2) := by
    convert (natural orders (factor orders N ^ 2)).times hu.magEq using 1
    rw [Nat.cast_pow]
    ring
  have hg := bitsEq Fixed.sizePos hd (by positivity) hx
  have hr : (Short.radius N:ℝ) = growthR N := Line.radEq N
  simp only [reciprocal,Parts.dyadicEq,invertEq Fixed.sizePos hd hu hz,hg]
  simp only [factor,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hr,Nodal.reciprocal,Nodal.needBits,mul_assoc]
  rfl

