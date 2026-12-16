import FastRadialDrift
import FastRootReport
namespace Rectangles.Analysis.Digits.Fast.Radial
open Line Line.Fixed Line.ZTransform Seeds
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W n : ℕ} {w p : Bool}

open CyclicRow.Width (Products ShrinkFits vector products shrinkFits)
theorem sizes (ha : a < n) (hh : H ≤ R) (hj : j ≤ steps H) :
    let v := raw H a n j
    Products (12*R+1100) v v ∧ ShrinkFits (12*R+1102) (times v v) (2*steps H) ∧
      ShrinkFits (12*R+1102) v (2*steps H-H) := by
  have he : ‖x H a n j‖ ≤ 2^1 := by rw [pow_one]; exact (error H ha hj).2
  have hv := vector (signedCap (B:=2*steps H) (c:=1) (v:=raw H a n j)
    he (show 1+2*steps H+2 ≤ 2*steps H+4 by omega)) le_rfl
  have hp := products hv hv (w:=12*R+1100) (by unfold steps; omega)
  exact ⟨hp,shrinkFits hp.result (by unfold steps; omega) (by omega),
    shrinkFits hv (by omega) (by unfold steps; omega)⟩

open Safe
def index (N i : ℕ) := (2*precision N+69)*i
def den (N : ℕ) := 9*grid N
theorem indexLt (hn : 2^32 ≤ N) (hi : i ≤ N.sqrt) : index N i < den N := by
  have hp : precision N ≤ 2*(N.sqrt+1) := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [mul_comm,pow_mul,sq]
    have hx : N.sqrt+1 < 2^(N.sqrt+1) := Nat.lt_two_pow_self
    nlinarith [Nat.lt_succ_sqrt N]
  have hs : 100 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
  have he : N ≤ grid N := by have := (gridAll N).2; omega
  unfold index den
  apply lt_of_le_of_lt (Nat.mul_le_mul (show 2*precision N+69 ≤ 5*N.sqrt by omega) hi)
  nlinarith [Nat.sqrt_le N]

theorem targetEq (N i : ℕ) : Complex.exp (target (index N i) (den N)) = safePoint N 0 ^ i := by
  have ha : argument false (2*↑(index N i)) (den N) =
      (i:ℂ)*argument false (radialFactor N) (9*grid N) := by
    apply Complex.ext <;> simp [argument,den,index,radialFactor,Complex.mul_re,Complex.mul_im]
    ring
  rw [target,ha,Complex.exp_neg,Complex.exp_nat_mul,radialEq,← inv_pow,inv_inv]
  simp [safePoint]
