import PrecisionRule
import TreeSamples
noncomputable section
namespace Rectangles.Analysis.Safe
open Real Finset Poles Geometry

def rounded (N : ℕ) (U : ℕ → ℂ) (s : ℕ) := quant (places N) (U s)
def invert (N : ℕ) (U : ℕ → ℂ) (k : ℕ) :=
  recoverAt (grid N) k (boosted N) (root (grid N)) U
def finalValue (N : ℕ) (U : ℕ → ℂ) (k : ℕ) :=
  quant (places N) (quant (places N) (wideSpreadMain N k) + invert N (rounded N U) k)
def loss (N : ℕ) (U : ℕ → ℂ) :=
  (boosted N^N)⁻¹ * meanNorm (grid N) (fun s => U s - safeData N s)

theorem placesStep (N : ℕ) : stepSize (places N) ≤ 1/16 := by
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 4 ≤ places N by unfold places; omega)
  exact (inv_anti₀ (by positivity) he).trans_eq (by norm_num)

theorem placesError (N : ℕ) : (boosted N^N)⁻¹ * stepSize (places N) ≤ 1/16 := by
  let L := exponentBits N
  have he : depth N*N ≤ L * log 2 := exponentCeiling N
  have he' := exp_le_exp.mpr he
  rw [exp_nat_mul,exp_log (by norm_num)] at he'
  have hr : boosted N = exp (-depth N) := by
    unfold boosted radius depth
    push_cast
    congr 1
    ring
  rw [hr,← exp_nat_mul,← exp_neg,show -((N:ℝ) * -depth N) = depth N*N by ring]
  change _ * ((2:ℝ)^(4+L))⁻¹ ≤ _
  rw [pow_add,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [he']

variable {N k n : ℕ}
theorem safeStable (hN : 2 ≤ N) (hk : k ≤ N) (U V : ℕ → ℂ) :
    ‖invert N U k - invert N V k‖ ≤
      (boosted N^N)⁻¹ * meanNorm (grid N) (fun s => U s - V s) := by
  have hm : 0 < grid N := by have := (gridBounds N hN).1; omega
  obtain ⟨hl,hu⟩ : 0 < boosted N ∧ boosted N < 1 := radiusUnit _ _ hm
  exact stable (primitiveRoot hm) hm hk hl hu.le U V

theorem roundedBound (hN : 2 ≤ N) (hk : k ≤ N) (U : ℕ → ℂ) :
    ‖invert N (rounded N U) k - invert N U k‖ ≤ 1/16 := by
  have hm : 0 < grid N := by have := (gridBounds N hN).1; omega
  have hr : 0 < boosted N := (radiusUnit _ _ hm).1
  refine (safeStable hN hk _ _).trans (le_trans ?_ (placesError N))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [meanNorm,div_le_iff₀ (by positivity),mul_comm]
  exact (sum_le_sum (s := range (grid N)) (fun s _ =>
    quantBound (places N) (U s))).trans_eq (by simp)

theorem finalBound (hN : 2 ≤ N) (hk : 0 < k) (hu : k ≤ N) (U : ℕ → ℂ) :
    ‖finalValue N U k - target k‖ ≤ 1/4 + loss N U := by
  have hb (z : ℂ) := (quantBound (places N) z).trans (placesStep N)
  have hw := (wideSpreadBound hN hk hu).trans (wideMargin hN)
  rw [jointMainEq,mainPolesEq] at hw
  have hm := (norm_sub_le_norm_sub_add_norm_sub _ (wideSpreadMain N k) _).trans
    (add_le_add (hb _) hw)
  have hi := (norm_sub_le_norm_sub_add_norm_sub _ (invert N U k) _).trans
    (add_le_add (roundedBound hN hu U) (safeStable hN hu U (safeData N)))
  let v := quant (places N) (wideSpreadMain N k) + invert N (rounded N U) k
  have hv : ‖v - safeEstimate N k‖ ≤ (1/16 + 1/32) + (1/16 + loss N U) := by
    unfold v safeEstimate
    rw [add_sub_add_comm]
    exact norm_add_le_of_le hm hi
  refine (norm_sub_le_norm_sub_add_norm_sub _ v _).trans ?_
  refine (add_le_add (hb v) ((norm_sub_le_norm_sub_add_norm_sub _ (safeEstimate N k) _).trans
    (add_le_add hv (safePackedBound hN hu)))).trans_eq ?_
  ring

theorem stableCounts (hN : 2 ≤ N) (U : ℕ → ℂ) (he : loss N U < 1/4) (hn : n ≤ N) :
    countFrom N (finalValue N U) n = ((rectangles n).card : ℤ) := by
  refine (countCorrect _ ?_ n hn).trans (formulaCounts hn)
  intro k hk hu
  exact lt_of_le_of_lt (finalBound hN hk hu U) (by linarith)

def solve (N n : ℕ) :=
  if 2 ≤ N then countFrom N (finalValue N (tableData (balanced N) N)) n
  else output N 1 (exactS (fun _ => 1)) (exactE (Nat.sqrt N) 1 (fun _ => 1)) n

theorem solveCorrect (hn : n ≤ N) : solve N n = ((rectangles n).card : ℤ) := by
  unfold solve
  split
  · apply stableCounts (by assumption) _ _ hn
    rw [dataEq]
    simp [loss,meanNorm]
  · exact exactCount N n hn

#print axioms solveCorrect
end Rectangles.Analysis.Safe
