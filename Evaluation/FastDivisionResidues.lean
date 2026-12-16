import FastDivisionBounds
import FastRamBias

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w s t k L : ℕ} {A D x y q : ℤ}

open Division

def asWords (w : ℕ) (u : ℤ × ℤ) : Word w × Word w := (u.1,u.2)

def reciprocalStep (d : Word w) (u : Word w × Word w) : Word w × Word w :=
  (u.1 * (alu .sub (alu .add u.2 u.2) (d*u.1)),u.2*u.2)

def iterations (d : Word w) (u : Word w × Word w) : ℕ → Word w × Word w
  | 0 => u
  | k+1 => reciprocalStep d (iterations d u k)

theorem reciprocalStepEq (w : ℕ) (D : ℤ) (p : ℤ × ℤ) :
    reciprocalStep (D:Word w) (asWords w p) = asWords w (advance D p) := by
  simp only [reciprocalStep,asWords,addEq,subEq,advance,Int.cast_mul,Int.cast_sub,
    Int.cast_add,two_mul,pow_two]

theorem iterationsEq (w : ℕ) (D : ℤ) (p : ℤ × ℤ) (k : ℕ) :
    iterations (D:Word w) (asWords w p) k = asWords w (Division.run D p k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterations,ih,reciprocalStepEq,Division.run]

theorem compareEq (hx : 0 ≤ x) (hX : x < 2^w) (hy : 0 ≤ y) (hY : y < 2^w) :
    alu .lt (x:Word w) (y:Word w) = if x < y then 1 else 0 := by
  have he : (x:Word w).val < (y:Word w).val ↔ x < y := by
    rw [← Int.ofNat_lt, valSigned hx hX, valSigned hy hY]
  simp only [alu,he]
  split <;> simp [wrapEq]

def fixResidue (a d q : Word w) : Word w × Word w :=
  let r := alu .sub a (q*d)
  let inc := alu .sub 1 (alu .lt r d)
  (alu .add q inc,alu .sub r (inc*d))

theorem fixResidueEq (hd : 0 < D) (hD : D < 2^w)
    (hr : 0 ≤ A-q*D) (hR : A-q*D < 2^w) :
    fixResidue (A:Word w) (D:Word w) (q:Word w) = asWords w (correct A D q) := by
  simp only [fixResidue,subEq,addEq,← Int.cast_mul,← Int.cast_sub,compareEq hr hR hd.le hD]
  by_cases h : A-q*D < D
  · simp [asWords,correct,h]
  · simp [asWords,correct,h]

def finishQuotient (a d u shiftBy : Word w) :=
  fixResidue a d (alu .shr (a*u) shiftBy)

theorem finishQuotientEq (hs : 0 < s) (hk : 0 < k)
    (hl : (2:ℤ)^t ≤ D) (hh : D < 2*2^t) (hD : D < 2^w)
    (ha : 0 ≤ A) (hA : A < 2^L) (hL : 0 < L) (hw : L+(s+t)*2^k ≤ w) :
    let p := reciprocalPair s t D k
    finishQuotient (A:Word w) (D:Word w) (p.1:Word w) (((s+t)*2^k:ℕ):Word w) =
      asWords w (divide (2^s) (2^t) D A k) := by
  intro p
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hb,hB,_,hr,hu⟩ := quotientBounds hs hk hl hh ha hA hw
  have hdv : p.2 = 2^((s+t)*2^k) := pairDenominator _ _ _ _
  have hx : A < 2^w := hA.trans_le (pow_le_pow_right₀ (by decide) (by omega))
  rw [finishQuotient,← Int.cast_mul,shiftSigned hb hB (by omega : (s+t)*2^k < w),← hdv]
  exact fixResidueEq hd hD hr (hu.trans_lt hx)

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
