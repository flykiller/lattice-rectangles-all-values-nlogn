import IntegerSources
noncomputable section
namespace Rectangles.Analysis.Line.ZTransform
open Fixed Safe Far Poles
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
variable {N M i : ℕ} {u : Inputs}

theorem scaleError (hM : 2 ≤ M) (h : admissible N M u) (hi : i ≤ M) :
    ‖scaleOut M i * outValue M u i - Safe.invert M (prunedData M) i‖ ≤ 1/16 := by
  have hm : 0 < grid M := by have := (gridBounds M hM).1; omega
  have he := transformError hM h (hi.trans_lt (gridBounds M hM).1)
  have eq : Safe.invert M (prunedData M) i = scaleOut M i * ideal M i := by
    unfold Safe.invert recoverAt scaleOut ideal Radix.dft
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [div_eq_mul_inv,inv_pow,inv_pow,← pow_mul,← pow_mul,mul_comm j i]
  obtain ⟨hl,hu⟩ : 0 < boosted M ∧ boosted M < 1 := radiusUnit _ _ hm
  rw [eq,← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans ?_
  rw [scaleOut,norm_inv,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hl,Complex.norm_natCast]
  have hr := inv_anti₀ (pow_pos hl M) (pow_le_pow_of_le_one hl.le hu.le hi)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hr
    (show 0 ≤ stepSize (places M) by unfold stepSize; positivity)).trans (placesError M))
  field_simp

theorem ampGuard (M : ℕ) : amplitude M + 1 ≤ (2:ℝ)^Safe.guardBits M := by
  unfold amplitude Safe.guardBits
  rw [pow_add,pow_mul,show (grid M:ℝ) = 2^Safe.levels M by simp [grid,Safe.levels]]
  linarith only [one_le_pow₀ (n := 3) (one_le_pow₀ (n := Safe.levels M) (by norm_num : (1:ℝ) ≤ 2))]

theorem transformCap (hM : 2 ≤ M) (h : admissible N M u) (hi : i ≤ M) :
    ‖outValue M u i‖ ≤ 2^(Safe.levels M+Safe.guardBits M) := by
  have hm : 0 < grid M := by have := (gridBounds M hM).1; omega
  have he := transformError hM h (hi.trans_lt (gridBounds M hM).1)
  have hn : ‖(root (grid M))⁻¹‖ = 1 := by
    rw [norm_inv,(primitiveRoot hm).norm'_eq_one hm.ne',inv_one]
  have hb : ‖ideal M i‖ ≤ 2^Safe.levels M * amplitude M :=
    Radix.magnitude hn (fun j _ => pointBound hM j) i
  have hg : (grid M:ℝ) = 2^Safe.levels M := by simp [grid,Safe.levels]
  have hj := mul_le_mul_of_nonneg_left (stepSmall (places M)) (Nat.cast_nonneg (α:=ℝ) (grid M))
  have hs := norm_add_le (outValue M u i - ideal M i) (ideal M i)
  rw [sub_add_cancel] at hs
  rw [pow_add]
  refine hs.trans ((add_le_add (he.trans hj) hb).trans ?_)
  rw [hg]
  exact le_trans (by ring_nf; exact le_rfl : _ ≤ 2^Safe.levels M * (amplitude M + 1))
    (mul_le_mul_of_nonneg_left (ampGuard M) (by positivity))

theorem roundedScale (hM : 2 ≤ M) (h : admissible N M u) (hi : 0 < i)
    (hu : i ≤ N) (hm : N ≤ M) :
    ‖unpack (workBits M) (load u.scale i) * outValue M u i -
      scaleOut M i * outValue M u i‖ ≤ 1/16 := by
  rw [← sub_mul,norm_mul]
  refine (mul_le_mul (h.2.2.2 i hi hu) (transformCap hM h (hu.trans hm))
    (norm_nonneg _) (by unfold stepSize; positivity)).trans ?_
  have hh : stepSize (workBits M) ≤ stepSize (4 + (Safe.levels M + Safe.guardBits M)) :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold workBits; omega))
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq ?_
  rw [stepSize,pow_add]
  field_simp
  norm_num

def combinedValue (M : ℕ) (u : Inputs) (i : ℕ) :=
  unpack (workBits M + workBits M)
    (combine (2^workBits M) u (transform (2^workBits M) (Safe.levels M) u) i)

theorem finalError (hM : 2 ≤ M) (h : admissible N M u)
    (hi : 0 < i) (hu : i ≤ N) (hm : N ≤ M) :
    ‖combinedValue M u i - target i‖ ≤ 5/16 := by
  have hj := hu.trans hm
  have hw := (wideSpreadBound hM hi hj).trans (wideMargin hM)
  rw [jointMainEq,mainPolesEq] at hw
  have hmain := (norm_sub_le_norm_sub_add_norm_sub _ (wideSpreadMain M i) _).trans
    (add_le_add (h.2.2.1 i hi hu) hw)
  have hinv := (norm_sub_le_norm_sub_add_norm_sub _ (scaleOut M i * outValue M u i) _).trans
    (add_le_add (roundedScale hM h hi hu hm) (scaleError hM h hj))
  have hcorr := (norm_sub_le_norm_sub_add_norm_sub _ (Safe.invert M (prunedData M) i) _).trans
    (add_le_add hinv ((safeStable hM hj _ (safeData M)).trans (prunedLoss hM)))
  have hz : ‖combinedValue M u i - safeEstimate M i‖ ≤
      (1/16+1/32)+((1/16+1/16)+1/16) := by
    rw [combinedValue,combine,macEq,safeEstimate,add_sub_add_comm]
    exact norm_add_le_of_le hmain hcorr
  exact (norm_sub_le_norm_sub_add_norm_sub _ (safeEstimate M i) _).trans
    ((add_le_add hz (safePackedBound hM hj)).trans_eq (by norm_num))

def coefficients (N M : ℕ) (u : Inputs) :=
  estimates (pairsOut N (2^workBits M) u (transform (2^workBits M) (Safe.levels M) u))

theorem recoverInput (hM : 2 ≤ M) (h : admissible N M u) (hm : N ≤ M) :
    FastSieve.exactInput N (coefficients N M u) := by
  intro w i hi hu
  have he := (readoutBound w i (combinedValue M u i)).trans (finalError hM h hi hu hm)
  have hh : roundedPair (combinedValue M u) w i = raw w i := by
    obtain ⟨l,r⟩ := abs_le.mp he
    rw [roundedPair,Int.floor_eq_iff]
    constructor <;> linarith
  rw [← hh,coefficients,estimates,pairsOut]
  rw [loadFn _ (show i < N+1 by omega)]
  simp only [ite_eq_right hi.ne',← pow_add,shrinkEq 0 (workBits M + workBits M),zero_add]
  cases w <;> simp [encode,roundedPair,combinedValue,readout,round_eq]

end Rectangles.Analysis.Line.ZTransform
