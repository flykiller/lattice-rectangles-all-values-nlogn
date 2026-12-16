import Dyadic
import FastSeedInteger
namespace Rectangles.Analysis.Line.Fixed
open Finset
open scoped Classical
noncomputable section
variable {B : ℕ}
-- All additions in a stored prefix column are integer additions.
def encode (B : ℕ) (z : ℂ) : VecZ :=
  (round (z.re*(2:ℝ)^B),round (z.im*(2:ℝ)^B))

def unpack (B : ℕ) (p : VecZ) : ℂ :=
  ⟨p.1 / (2:ℝ)^B,p.2 / (2:ℝ)^B⟩

theorem unpackAdd (B : ℕ) (p q : VecZ) :
    unpack B (p+q) = unpack B p + unpack B q := by
  apply Complex.ext <;> simp [unpack,add_div]

theorem unpackZero (B : ℕ) : unpack B 0 = 0 := by apply Complex.ext <;> simp [unpack]

theorem unpackSum {α : Type} (B : ℕ) (s : Finset α) (f : α → VecZ) :
    unpack B (∑ i ∈ s, f i) = ∑ i ∈ s, unpack B (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [unpackZero]
  | insert x s hx ih => rw [sum_insert hx,sum_insert hx,unpackAdd,ih]

theorem encodeBound (B : ℕ) (z : ℂ) :
    ‖unpack B (encode B z) - z‖ ≤ stepSize B := quantBound B z

theorem timesEq (A B : ℕ) (a b : VecZ) :
    unpack (A+B) (times a b) = unpack A a * unpack B b := by
  apply Complex.ext <;> simp [times,unpack,Complex.mul_re,Complex.mul_im,pow_add] <;>
    field_simp

theorem stepSmall (b : ℕ) : stepSize b ≤ 1 := by
  unfold stepSize; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

def fits (b : ℕ) (v : VecZ) :=
  |v.1| < (2:ℤ)^(b-1) ∧ |v.2| < (2:ℤ)^(b-1)

end
end Rectangles.Analysis.Line.Fixed

namespace Rectangles.Analysis.Line.Fixed
theorem floorRatio (x y : ℤ) (hy : 0 < y) : ⌊(x:ℝ)/y⌋ = x/y := by
  have hp : (0:ℝ) < y := by exact_mod_cast hy
  rw [Int.floor_eq_iff,le_div_iff₀ hp,div_lt_iff₀ hp]
  exact ⟨by exact_mod_cast Int.ediv_mul_le x hy.ne',
    by exact_mod_cast Int.lt_ediv_add_one_mul_self x hy⟩

theorem nearestEq (x y : ℤ) (hy : 0 < y) :
    nearest x y = round ((x:ℝ)/y) := by
  rw [nearest,round_eq,← floorRatio _ _ (by omega)]
  have he : (0:ℝ) < y := by exact_mod_cast hy
  congr 1
  push_cast
  field_simp

end Rectangles.Analysis.Line.Fixed

namespace Rectangles.Analysis.Line.ZTransform
open Fixed
theorem shrinkEq (A B : ℕ) (v : VecZ) :
    shrink (2^B) v = encode A (unpack (A+B) v) := by
  have aux (a : ℤ) : nearest a (2^B) = round ((a:ℝ) / 2^(A+B) * 2^A) := by
    rw [nearestEq _ _ (by positivity),pow_add]
    push_cast
    congr 1
    field_simp
  exact Prod.ext (aux _) (aux _)

theorem quantTight (B : ℕ) (z : ℂ) : ‖quant B z-z‖ ≤ 3/4 * stepSize B := by
  have hp : 0 ≤ stepSize B := by unfold stepSize; positivity
  have aux (x : ℝ) : (quantReal B x-x)^2 ≤ (stepSize B/2)^2 :=
    sq_le_sq.mpr ((quantRealBound B x).trans (le_abs_self _))
  rw [Complex.norm_def,Real.sqrt_le_iff,Complex.normSq_apply]
  refine ⟨by positivity,?_⟩
  change (quantReal B z.re-z.re)*(quantReal B z.re-z.re) +
    (quantReal B z.im-z.im)*(quantReal B z.im-z.im) ≤ _
  nlinarith only [aux z.re,aux z.im,sq_nonneg (stepSize B)]

end Rectangles.Analysis.Line.ZTransform

namespace Rectangles.Analysis.Digits.Fast.Series
open Line
noncomputable def asC (v : VecZ) : ℂ := ⟨v.1,v.2⟩
noncomputable def factor (N m : ℕ) : ℝ := 2*Real.pi/(9*grid N*m)

end Rectangles.Analysis.Digits.Fast.Series
