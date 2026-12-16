import Rational
import Intervals
noncomputable section
namespace Rectangles.Analysis
open Finset

def rad (N : ℕ) := radius (grid N) (precision N)
def point (N s : ℕ) := (rad N : ℂ) * root (grid N)^s
def values (N : ℕ) (w : Bool) (s : ℕ) :=
  ∑ j ∈ indices (Nat.sqrt N), query N w (point N s) j
def pack (u v : ℂ) := u + v * Complex.I
def data (N s : ℕ) := pack (values N false s) (values N true s)
def mainValue (N k : ℕ) :=
  pack (rationalCoeff (Nat.sqrt N) (weights N) false k)
    (rationalCoeff (Nat.sqrt N) (weights N) true k)

/-- Both corrections use a single complex transform. -/
def estimate (N k : ℕ) :=
  mainValue N k + recoverAt (grid N) k (rad N) (root (grid N)) (data N)

def target (k : ℕ) := pack (raw false k) (raw true k)
def aliasAt (N k : ℕ) (w : Bool) :=
  leakage (correctionCoeff (Nat.sqrt N) (weights N) w) (grid N) k (rad N)

theorem valueSeries {N : ℕ} (hN : 2 ≤ N) (w : Bool) :
    values N w = sample (correctionCoeff (Nat.sqrt N) (weights N) w)
      (rad N) (root (grid N)) := by
  have hm : 0 < grid N := lt_trans (by omega) (gridBounds N hN).1
  have hz : IsPrimitiveRoot (root (grid N)) (grid N) := Complex.isPrimitiveRoot_exp _ hm.ne'
  obtain ⟨hl,hu⟩ : 0 < rad N ∧ rad N < 1 := radiusUnit _ _ hm
  funext s
  have he : ‖point N s‖ = rad N := by
    rw [point,norm_mul,norm_pow,hz.norm'_eq_one hm.ne',one_pow,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
  rw [values,← intervalIdentity N (by omega),← correctionSeries N (by omega) w
    (by rw [he]; exact hl) (by rw [he]; exact hu)]
  rfl

theorem singleEstimate {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) (w : Bool) :
    rationalCoeff (Nat.sqrt N) (weights N) w k +
      recoverAt (grid N) k (rad N) (root (grid N)) (values N w) =
        (raw w k : ℂ) + aliasAt N k w := by
  have hm : 0 < grid N := lt_trans (by omega) (gridBounds N hN).1
  have hz : IsPrimitiveRoot (root (grid N)) (grid N) := Complex.isPrimitiveRoot_exp _ hm.ne'
  obtain ⟨hl,hu⟩ : 0 < rad N ∧ rad N < 1 := radiusUnit _ _ hm
  have hs := absolute (by norm_num : (0 : ℝ) ≤ 8) (actualGrowth N (by omega) w) hl hu
  rw [valueSeries hN, inversion hz (lt_of_le_of_lt hk (gridBounds N hN).1) hl hs,
    ← add_assoc,weightedSplit (Nat.lt_succ_sqrt N) hk _ (actualWeights N (by omega)).2]
  rfl

theorem recoverPack (M k : ℕ) (r : ℝ) (ζ : ℂ) (u v : ℕ → ℂ) :
    recoverAt M k r ζ (fun s => pack (u s) (v s)) =
      pack (recoverAt M k r ζ u) (recoverAt M k r ζ v) := by
  simp only [recoverAt,pack,add_div,sum_add_distrib,mul_add,mul_div_right_comm _ Complex.I,
    ← sum_mul,mul_assoc]

theorem packedIdentity {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) :
    estimate N k - target k = pack (aliasAt N k false) (aliasAt N k true) := by
  have hf := singleEstimate hN hk false
  have ht := singleEstimate hN hk true
  unfold estimate mainValue target data
  rw [recoverPack]
  unfold pack
  linear_combination hf + Complex.I * ht

theorem packedBound {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) :
    ‖estimate N k - target k‖ ≤ 2 * budget 8 N := by
  rw [packedIdentity hN hk,pack,two_mul]
  have hb (w : Bool) : ‖aliasAt N k w‖ ≤ budget 8 N :=
    leakageBound (by norm_num) (actualGrowth N (by omega) w) hN hk
      (gridBounds N hN).1 (gridBounds N hN).2.1 (precisionBound N)
  exact norm_add_le_of_le (hb false) (by rw [norm_mul,Complex.norm_I,mul_one]; exact hb true)

def readout (w : Bool) (z : ℂ) := if w then z.im else z.re
def roundedPair (Z : ℕ → ℂ) (w : Bool) (k : ℕ) : ℤ := ⌊readout w (Z k) + 1/2⌋
def countFrom (N : ℕ) (Z : ℕ → ℂ) := output N 1 (roundedPair Z) (fun _ _ => 0)

theorem readoutBound (w : Bool) (k : ℕ) (z : ℂ) :
    |readout w z - (raw w k : ℝ)| ≤ ‖z - target k‖ := by
  cases w
  · simpa [readout,target,pack] using Complex.abs_re_le_norm (z - target k)
  · simpa [readout,target,pack] using Complex.abs_im_le_norm (z - target k)

theorem countCorrect {N : ℕ} (Z : ℕ → ℂ)
    (err : ∀ k, 0 < k → k ≤ N → ‖Z k - target k‖ < 1/2) (n : ℕ) (hn : n ≤ N) :
    countFrom N Z n = formula N n := by
  refine outputCorrect N (Nat.sqrt N) (Nat.lt_succ_sqrt N) 1 (by decide)
    (fun _ => 1) (fun _ _ => rfl) _ _ ?_ n hn
  intro w k hk hkN
  have ha := abs_lt.mp (lt_of_le_of_lt (readoutBound w k (Z k)) (err k hk hkN))
  have hr : roundedPair Z w k = raw w k := by
    rw [roundedPair,Int.floor_eq_iff]
    constructor <;> linarith
  dsimp only
  rw [combinedCorrect N _ k (Nat.lt_succ_sqrt N) hkN 1 _ (fun _ _ => rfl),hr]
  simp [raw]

theorem packedCertified {N : ℕ} (hN : 2 ≤ N) (Z : ℕ → ℂ)
    (test : ∀ k, 0 < k → k ≤ N → ‖Z k - estimate N k‖ + 2 * budget 8 N < 1/2)
    (n : ℕ) (hn : n ≤ N) : countFrom N Z n = formula N n := by
  apply countCorrect Z _ n hn
  intro k hk hkN
  exact lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub (Z k) (estimate N k) (target k)).trans
    (add_le_add le_rfl (packedBound hN hkN))) (test k hk hkN)

theorem exactGrid :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n ≤ N, countFrom N (estimate N) n = formula N n := by
  obtain ⟨A,hA⟩ := actualAliasing (1/4) (by norm_num)
  refine ⟨max 2 A,?_⟩
  intro N hN n hn
  apply countCorrect _ _ n hn
  intro k _ hk
  rw [packedIdentity (by omega) hk,pack]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  have h (w : Bool) : ‖aliasAt N k w‖ < 1/4 := hA N (by omega) k hk w
  linarith [h false,h true]

#print axioms packedCertified
#print axioms exactGrid
end Rectangles.Analysis
