import FastFarCore
import FastLevelRange
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}

open Finset Polynomial
theorem abscEq (N s d : ℕ) :
    (absc N s d:ℂ)/(Short.modulus N:ℂ) =
      (localX N s (uniformPlan N d).J:ℂ) := by
  have hg : (Short.modulus N:ℝ) = grid N := by simp [Short.modulus,grid]
  have hq : 0 < Short.modulus N := by unfold Short.modulus; positivity
  have hx : (Strip.cellCount N d:ℝ) = (uniformPlan N d).J := by simp [Strip.cellCount,uniformPlan]
  have hf : ⌊(s:ℝ)/grid N * (uniformPlan N d).J⌋ =
      (s*Strip.cellCount N d)/Short.modulus N := by
    rw [← hg,← hx,div_mul_eq_mul_div,← Int.cast_natCast (R:=ℝ) s,← Int.cast_mul]
    exact floorRatio _ _ hq
  rw [← Complex.ofReal_intCast,← Complex.ofReal_intCast,← Complex.ofReal_div]
  congr 1
  unfold localX
  dsimp only
  rw [hf,← hg,← hx]
  simp only [absc,Strip.slopeNum,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_one,
    Int.cast_ofNat,Int.cast_natCast]
  have hp : (0:ℝ) < Short.modulus N := by exact_mod_cast hq
  field_simp
  ring

theorem factorEq {a g : ℂ} (hg : g ≠ 0) {i : ℕ} (hi : i < 94) :
    a^i*g^(94-i)/g^94 = (a/g)^i := by
  have he : g^94 = g^i*g^(94-i) := by rw [← pow_add,Nat.add_sub_of_le hi.le]
  rw [div_pow,he,mul_div_mul_right _ _ (pow_ne_zero _ hg)]

theorem numeratorEq (N s d k : ℕ) (v : Coeffs) :
    unpack k (numerator N s d v) / (Short.modulus N:ℂ)^94 =
      (poly k v).eval (localX N s (uniformPlan N d).J : ℂ) := by
  have hg : (Short.modulus N:ℂ) ≠ 0 := by
    exact_mod_cast (show Short.modulus N ≠ 0 by unfold Short.modulus; positivity)
  simp only [numerator,terms,Fin.sum_ofFn,unpackSum,Finset.sum_div,Transfer.scaledEq,
    Int.cast_mul,Int.cast_pow,poly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_div_assoc,factorEq hg i.isLt,abscEq]

theorem combineEq (N s k : ℕ) (x : Pile) :
    unpack k (combine N s x).data / (Short.modulus N:ℂ)^94 =
      stackEval N s (Transfer.decode k x) ∧ (combine N s x).reads = 94*x.length := by
  induction x with
  | nil => simp [combine,Transfer.decode,stackEval,unpackZero]
  | cons a xs ih =>
    rcases a with ⟨d,v⟩
    change _ = stackEval N s ((d,poly k v)::Transfer.decode k xs) ∧ _
    have hc : (terms N s d v).length = 94 := by simp only [terms,List.length_ofFn]
    constructor
    · change unpack k (numerator N s d v + (combine N s xs).data) / _ = _
      rw [unpackAdd,add_div,numeratorEq,ih.1,stackEval]
    · change (terms N s d v).length + (combine N s xs).reads = 94*(xs.length+1)
      rw [hc,ih.2]
      omega

end Rectangles.Analysis.Digits.Fast.Level
