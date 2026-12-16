import FastPoleCore
import FastRegQuery
import FastInterpBall
namespace Rectangles.Analysis.Digits.Fast.Interp
open Line Line.Fixed Safe Far Finset
open Series (asC Fraction)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s n k d b : ℕ}

open Nodal (orders)
open Level
variable {a c : ℕ} {w p : Bool}


theorem evalBound (N : ℕ) (f : Fraction) (v : Words.Vector) :
    ‖Series.evalAt N (Series.val f) v‖ ≤ (charge orders v:ℝ) := by
  let g := canonical f
  have hp : 0 < g.den := (canonicalSpec f).1
  let z := Series.val g
  let t := Series.val (normalized N g)
  let x := fun i => unpack (Words.rowBits N) (v i)
  have he : Series.evalAt N (Series.val f) v =
      ∑ j : Fin orders, Fixed.component x j.val * t^j.val := by
    rw [← (canonicalSpec f).2, Series.evalAt,seriesEq (meshPos N z),← Fin.sum_univ_eq_sum_range]
    simp only [t,pointEq N hp]
    rfl
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have hu : ‖t‖ ≤ 1 := unitBound N hp
  calc
    _ ≤ ∑ _j : Fin orders, (mass orders v:ℝ) := by
      refine sum_le_sum ?_
      intro j _
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans
        (componentBound (massBound v (Words.rowBits N)) _)
    _ = _ := by simp [charge]

theorem columnValid (N a : ℕ) (f : Fraction) (v : Words.Vector) :
    Ball.Valid a (column orders id N a (Words.rowBits N) (roots orders a) f v)
      (Series.evalAt N (Series.val f) v) :=
  ⟨evalBound N f v,interpError N a f v⟩


theorem exactValid (a b : ℕ) (v : VecZ) : Ball.Valid a (exactZ b v) (unpack b v) := by
  constructor
  · rw [Center.scaleCast,norm_div,norm_pow,Complex.norm_ofNat]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans
      (Series.vectorGood _).bounded
  · simp only [exactZ,Transfer.ratioEq,Nat.cast_one,div_one,sub_self,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (small a)

theorem rationalValid (a h t : ℕ) : Ball.Valid a (rational h t) ((h:ℂ)/t) := by
  constructor
  · rw [norm_div,Complex.norm_natCast,Complex.norm_natCast]
    by_cases ht : t = 0
    · simp [ht,rational]
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht)
  · have he : Series.val (rational h t).out = (h:ℂ)/t := by
      apply Complex.ext <;> simp [rational,Series.val,Complex.div_natCast_re,Complex.div_natCast_im]
    rw [he,sub_self,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (small a)



theorem weightValid (a N : ℕ) (p : Bool) (r : Row) (k : ℕ) :
    Ball.Valid a (weight N p (Line.index r k)) (wt N p r.start + Line.slope N p r*k) := by
  have he : wt N p r.start + Line.slope N p r*k = wt N p (Line.index r k) := by
    cases p <;> simp [wt,Line.slope,Line.index]
    ring
  rw [he]
  cases p
  · simpa [weight,wt] using rationalValid a 1 1
  · exact rationalValid _ _ _

theorem slopeValid (a N : ℕ) (p : Bool) (r : Row) :
    Ball.Valid a (slopeZ N p r) (Line.slope N p r) := by
  cases p
  · simpa [slopeZ,Line.slope] using rationalValid a 0 1
  · exact rationalValid _ _ _

end Rectangles.Analysis.Digits.Fast.Interp
