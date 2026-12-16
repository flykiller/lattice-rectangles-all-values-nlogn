import FastCatalogArithmetic
import FastPoleCore
import FastRegQuery
import FastInterpPoint
namespace Rectangles.Analysis.Digits.Fast.Interp
open Line Line.Fixed Safe Far Finset
open Series (asC Fraction)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s n k d b : ℕ}


theorem powEq (x : VecZ) (j : ℕ) : unpack 0 (powZ x j) = (unpack 0 x)^j := by
  induction j with
  | zero => apply Complex.ext <;> simp [powZ,unpack]
  | succ i ih =>
    rw [powZ,show unpack 0 (times (powZ x i) x) = _ from timesEq 0 0 _ _,ih,pow_succ]

theorem dotEq (a b : ℕ) (u v : Fin n → VecZ) :
    unpack (b+a) (dot n u v) = ∑ i, unpack b (u i)*unpack a (v i) := by
  simp only [dot,Fin.sum_ofFn,unpackSum,timesEq]

theorem factorEq {x g : ℂ} (hg : g ≠ 0) {i : ℕ} (hi : i < n) :
    x^i*g^(n-i)/g^n = (x/g)^i := by
  have he : g^n = g^i*g^(n-i) := by rw [← pow_add,Nat.add_sub_of_le hi.le]
  rw [div_pow,he,mul_div_mul_right _ _ (pow_ne_zero _ hg)]

theorem evaluateEq (a b : ℕ) {f : Fraction} (h : 0 < f.den)
    (W : MatrixZ n) (v : Fin n → VecZ) :
    Series.val (evaluate n a b f W v) =
      ∑ j : Fin n, ((∑ i, unpack b (v i)*unpack a (W j i))/(n:ℂ)) * (Series.val f)^j.val := by
  have hg : (f.den:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [evaluate,Transfer.ratioEq,Nat.cast_mul,Nat.cast_pow,
    show (f.den.toNat:ℂ) = (f.den:ℂ) by exact_mod_cast Int.toNat_of_nonneg h.le,
    div_mul_eq_div_div,raw,Fin.sum_ofFn,unpackSum,Finset.sum_div,Finset.sum_div]
  refine sum_congr rfl ?_
  intro j _
  rw [Transfer.scaledEq,Int.cast_pow,show unpack (b+a) (times (dot n v (W j)) (powZ (f.re,f.im) j.val)) = _ from timesEq (b+a) 0 _ _,dotEq a b,powEq,mul_assoc,mul_div_assoc,
    factorEq hg j.isLt,← valEq,div_mul_eq_mul_div]

end Rectangles.Analysis.Digits.Fast.Interp
