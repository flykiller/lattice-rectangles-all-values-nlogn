import FastTransferDot
namespace Rectangles.Analysis.Digits.Fast.Transfer
open Line Line.Fixed Safe Far Finset Polynomial
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {N s m b : ℕ}

open Series

def smallAt (k : ℕ) (f : Fraction) :=
  decide ((f.re^2+f.im^2)*(2^k:ℤ)^2 ≤ f.den^2)

theorem smallEq (k : ℕ) {f : Fraction} (h : 0 < f.den) :
    smallAt k f = true ↔ ‖val f‖ ≤ stepSize k := by
  have hp : (0:ℝ) < f.den := by exact_mod_cast h
  have hs : 0 ≤ stepSize k := by unfold stepSize; positivity
  rw [smallAt,decide_eq_true_eq,← sq_le_sq₀ (norm_nonneg _) hs,Complex.sq_norm,
    Complex.normSq_apply,← pow_two,← pow_two,stepSize,← one_div]
  simp only [Series.val,div_pow,← add_div,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

def roundAt (k : ℕ) (f : Fraction) : VecZ :=
  if smallAt k f then 0 else
    (nearest (f.re*2^k) f.den,nearest (f.im*2^k) f.den)

theorem roundEq (N : ℕ) {f : Fraction} (h : 0 < f.den) :
    unpack (coeffBits N+2) (roundAt (coeffBits N+2) f) = Line.trim N (val f) := by
  rw [roundAt,Line.trim]
  split
  · next he => rw [ite_eq_left ((smallEq _ h).mp he),unpackZero]
  · next he =>
    rw [ite_eq_right (mt (smallEq _ h).mpr he),nearestEq _ _ h,nearestEq _ _ h]
    simp only [unpack,quant,quantReal,Series.val,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      div_mul_eq_mul_div]

def compute (A : ℕ → Weights) (b k : ℕ) (v : NodesZ) (j : ℕ) : VecZ :=
  roundAt k (Transfer.ratio b (A j).den (dot (A j) v))

theorem computeEq (N b : ℕ) (v : NodesZ) (j : ℕ) :
    unpack (coeffBits N+2) (compute line b (coeffBits N+2) v j) =
      Line.trim N ((transformV (values b v)).coeff j) := by
  have hp : 0 < (Transfer.ratio b (line j).den (dot (line j) v)).den := by
    have h := linePos j
    simp only [Transfer.ratio]
    positivity
  rw [compute,roundEq N hp,Transfer.ratioEq,dotEq]

end Rectangles.Analysis.Digits.Fast.Transfer
