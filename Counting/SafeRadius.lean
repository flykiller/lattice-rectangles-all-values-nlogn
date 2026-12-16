import Tree
noncomputable section
namespace Rectangles.Analysis.Safe
open Real Finset Geometry Poles Spread

variable {N k : ℕ}

def boosted (N : ℕ) := radius (grid N) (precision N + 32)

theorem logCube {x : ℝ} (hx : 0 ≤ x) :
    x^3 ≤ 1000^3 * exp (x*(gamma-2)) := by
  have he : x/1000 ≤ exp (x/1000) := by linarith only [add_one_le_exp (x/1000)]
  calc
    _ = 1000^3 * (x/1000)^3 := by ring
    _ ≤ 1000^3 * exp (x/1000)^3 := by gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [exp_le_exp]
      norm_num
      linarith only [hx,mul_le_mul_of_nonneg_left gammaLower hx]

theorem boostFactor (hN : 2 ≤ N) :
    boosted N ^ grid N ≤ exp (-44) * (N:ℝ)^(-gamma) := by
  have hm : 0 < grid N := by have := (gridBounds N hN).1; omega
  have he := radiusBound N _ _ (by omega) hm (precisionBound N)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  rw [boosted,radiusPow _ _ hm,radiusPow _ _ hm,← exp_add,exp_le_exp]
  push_cast
  linarith only [pi_gt_d4]

theorem boostAlias (hN : 2 ≤ N) (hk : k ≤ N) (w : Bool) :
    ‖leakage (correctionCoeff (Nat.sqrt N) (weights N) w) (grid N) k (boosted N)‖ ≤ 1/64 := by
  obtain ⟨hl,hu,_⟩ := gridBounds N hN
  have hm : 0 < grid N := by omega
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : 0 < boosted N := (radiusUnit _ _ hm).1
  have hs : boosted N ^ grid N ≤ 1/2 :=
    smallRadius N _ _ hN hm ((precisionBound N).trans
      (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (Nat.le_add_right _ _)))
  have ht := aliasTerm (by norm_num) (actualGrowth N (by omega) w) hN hk hl hu hr hs
  refine (tsum_of_norm_bounded (geomSummable.hasSum.mul_left _) ht).trans ?_
  change (3125*8*(N:ℝ)^2*log N^3*boosted N^grid N)*geomMass ≤ _
  have hn := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have he : 3125*8*1000^3*2164 ≤ exp 44 / 64 := by
    have h := expLower 44
    norm_num at h
    linarith only [h]
  calc
    _ ≤ 3125*8*(N:ℝ)^2*(1000^3 * exp (log N*(gamma-2)))*
        (exp (-44)*(N:ℝ)^(-gamma))*2164 := by
      apply mul_le_mul_of_nonneg_left geomMassBound (by positivity) |>.trans
      gcongr
      · exact logCube hn
      · exact boostFactor hN
    _ = (3125*8*1000^3*2164) / exp 44 := by
      have hh : (N:ℝ)^2 * exp (log N*(gamma-2)) * (N:ℝ)^(-gamma) = 1 := by
        rw [rpow_def_of_pos hp]
        conv => lhs; lhs; lhs; lhs; rw [← exp_log hp]
        rw [← exp_nat_mul,← exp_add,← exp_add]
        push_cast
        ring_nf
        exact exp_zero
      rw [exp_neg]
      linear_combination 3125*8*1000^3*2164 / exp 44 * hh
    _ ≤ _ := by rw [div_le_iff₀ (exp_pos _)]; linarith only [he]

def safePoint (N s : ℕ) := (boosted N : ℂ) * root (grid N)^s
def safeValues (N : ℕ) (w : Bool) (s : ℕ) :=
  ∑ j ∈ indices (Nat.sqrt N), query N w (safePoint N s) j
def safeData (N s : ℕ) := pack (safeValues N false s) (safeValues N true s)
def safeEstimate (N k : ℕ) :=
  mainValue N k + recoverAt (grid N) k (boosted N) (root (grid N)) (safeData N)

def safeAliasAt (N k : ℕ) (w : Bool) :=
  leakage (correctionCoeff (Nat.sqrt N) (weights N) w) (grid N) k (boosted N)

theorem safeValueSeries {N : ℕ} (hN : 2 ≤ N) (w : Bool) :
    safeValues N w = sample (correctionCoeff (Nat.sqrt N) (weights N) w)
      (boosted N) (root (grid N)) := by
  have hm : 0 < grid N := lt_trans (by omega) (gridBounds N hN).1
  have hz : IsPrimitiveRoot (root (grid N)) (grid N) := Complex.isPrimitiveRoot_exp _ hm.ne'
  obtain ⟨hl,hu⟩ : 0 < boosted N ∧ boosted N < 1 := radiusUnit _ _ hm
  funext s
  have he : ‖safePoint N s‖ = boosted N := by
    rw [safePoint,norm_mul,norm_pow,hz.norm'_eq_one hm.ne',one_pow,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
  rw [safeValues,← intervalIdentity N (by omega),← correctionSeries N (by omega) w
    (by rw [he]; exact hl) (by rw [he]; exact hu)]
  rfl

theorem safeSingleEstimate {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) (w : Bool) :
    rationalCoeff (Nat.sqrt N) (weights N) w k +
      recoverAt (grid N) k (boosted N) (root (grid N)) (safeValues N w) =
        (raw w k : ℂ) + safeAliasAt N k w := by
  have hm : 0 < grid N := lt_trans (by omega) (gridBounds N hN).1
  have hz : IsPrimitiveRoot (root (grid N)) (grid N) := Complex.isPrimitiveRoot_exp _ hm.ne'
  obtain ⟨hl,hu⟩ : 0 < boosted N ∧ boosted N < 1 := radiusUnit _ _ hm
  have hs := absolute (by norm_num : (0 : ℝ) ≤ 8) (actualGrowth N (by omega) w) hl hu
  rw [safeValueSeries hN, inversion hz (lt_of_le_of_lt hk (gridBounds N hN).1) hl hs,
    ← add_assoc,weightedSplit (Nat.lt_succ_sqrt N) hk _ (actualWeights N (by omega)).2]
  rfl

theorem safePackedIdentity {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) :
    safeEstimate N k - target k = pack (safeAliasAt N k false) (safeAliasAt N k true) := by
  have hf := safeSingleEstimate hN hk false
  have ht := safeSingleEstimate hN hk true
  unfold safeEstimate mainValue target safeData
  rw [recoverPack]
  unfold pack
  linear_combination hf + Complex.I * ht

theorem safePackedBound {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) :
    ‖safeEstimate N k - target k‖ ≤ 2 * (1/64 : ℝ) := by
  rw [safePackedIdentity hN hk,pack,two_mul]
  have hb (w : Bool) : ‖safeAliasAt N k w‖ ≤ 1/64 :=
    boostAlias hN hk w
  exact norm_add_le_of_le (hb false) (by rw [norm_mul,Complex.norm_I,mul_one]; exact hb true)


end Rectangles.Analysis.Safe
