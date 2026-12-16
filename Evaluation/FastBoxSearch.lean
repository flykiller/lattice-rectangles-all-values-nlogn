import FastIndexSearch
import FastSeriesRow
import FastStripExact
import SampleRanks
namespace Rectangles.Analysis.Digits.Fast.Box
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N m s l r : ℕ} {C : ChartZ}


theorem rankEq {f : VecZ → Bool} {P : VecZ → Prop} (h : ∀ i, f i = true ↔ P i)
    (t : Array VecZ) : rank f t = binaryRank P t := by
  classical
  have he (n i j : ℕ) : search f t n i j = splitRank P t n i j := by
    induction n generalizing i j with
    | zero => rfl
    | succ n ih =>
      simp only [search,splitRank,ih]
      split
      · exact if_congr (h _) rfl rfl
      · rfl
  exact he _ _ _

theorem normalized (x y : ℤ) :
    0 < (normPair x y).2 ∧ ((normPair x y).1:ℝ)/(normPair x y).2 = (x:ℝ)/y := by
  unfold normPair
  split
  · subst y; simp
  · split <;> simp <;> omega

theorem leSlopeEq (a b : ℤ) (p : VecZ) :
    leSlope a b p = true ↔ tilt p ≤ (b:ℝ)/a := by
  obtain ⟨hl,hu⟩ := normalized p.2 p.1
  obtain ⟨hr,hv⟩ := normalized b a
  rw [tilt,← hu,← hv,div_le_div_iff₀ (by exact_mod_cast hl) (by exact_mod_cast hr)]
  simp only [leSlope,decide_eq_true_eq]
  norm_cast

noncomputable def angles (A B : ℕ) := (sortedByZ (directions A B) tilt).toArray

theorem codeEq (A B : ℕ) (a b : ℤ) :
    code A a b (angles A B) = orderCode A B a b := by
  simp only [code,rankEq (leSlopeEq a b),orderCode,directionZ,chooseTilt,lastGood,angles,flipped]

end Rectangles.Analysis.Digits.Fast.Box
