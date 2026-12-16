import Guard
noncomputable section
namespace Rectangles.Analysis.Safe
open Real Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N s j n : ℕ}

def allowance (N : ℕ) := stepSize (places N) / (4*Nat.sqrt N)
def keep (N s j : ℕ) := allowance N < guardBound N s j
def guarded (N : ℕ) (w : Bool) (s : ℕ) :=
  ∑ j ∈ (indices (Nat.sqrt N)).filter (keep N s),
    treeQuery (balanced N) N w (safePoint N s) j
def guardedData (N s : ℕ) := pack (guarded N false s) (guarded N true s)

theorem dropped (hN : 2 ≤ N) (s : ℕ) (w : Bool) :
    ‖guarded N w s - safeValues N w s‖ ≤ stepSize (places N)/2 := by
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have he : 0 ≤ allowance N := by unfold allowance stepSize; positivity
  simp only [guarded,treeQueryEq,safeValues,sum_filter,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ indices (Nat.sqrt N), allowance N := by
      apply sum_le_sum
      intro j _
      by_cases h : keep N s j
      · simpa only [ite_eq_left h,sub_self,norm_zero] using he
      rw [ite_eq_right h,zero_sub,norm_neg]
      exact (guardCorrect hN s j w).trans (le_of_not_gt h)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,indices,Nat.card_Ico]
      have h : ((2*Nat.sqrt N-1:ℕ):ℝ) ≤ 2*Nat.sqrt N := by
        exact_mod_cast Nat.sub_le (2*Nat.sqrt N) 1
      refine (mul_le_mul_of_nonneg_right h he).trans_eq ?_
      unfold allowance
      field_simp
      ring

theorem guardedLoss (hN : 2 ≤ N) : loss N (guardedData N) ≤ 1/16 := by
  have hm : 0 < grid N := by have := (gridBounds N hN).1; omega
  have hr : 0 < boosted N := (radiusUnit _ _ hm).1
  have hd (s : ℕ) : ‖guardedData N s - safeData N s‖ ≤ stepSize (places N) := by
    rw [guardedData,safeData,pack,pack,add_sub_add_comm,← sub_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one]
    exact (add_le_add (dropped hN s false) (dropped hN s true)).trans_eq (by ring)
  refine le_trans ?_ (placesError N)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [meanNorm,div_le_iff₀ (by positivity),mul_comm]
  exact (sum_le_sum (s := range (grid N)) (fun s _ => hd s)).trans_eq (by simp)

theorem guardedCounts (hN : 2 ≤ N) (hn : n ≤ N) :
    countFrom N (finalValue N (guardedData N)) n = ((rectangles n).card : ℤ) :=
  stableCounts hN _ (lt_of_le_of_lt (guardedLoss hN) (by norm_num)) hn

def adaptive (N n : ℕ) :=
  if 2 ≤ N then countFrom N (finalValue N (guardedData N)) n else 0

theorem adaptiveCorrect (hn : n ≤ N) :
    adaptive N n = ((rectangles n).card : ℤ) := by
  unfold adaptive
  split
  · exact guardedCounts (by assumption) hn
  · have hh : n < 2 := by omega
    rw [← formulaCounts hn,formula,show n-1 = 0 by omega,direct,baseline]
    interval_cases n <;> norm_num

#print axioms adaptiveCorrect
end Rectangles.Analysis.Safe
