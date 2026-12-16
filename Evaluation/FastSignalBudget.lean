import FastSignalLookup

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

noncomputable def channel (N s : ℕ) (w : Bool) :=
  ∑ j ∈ keys N s, contribution N s j w

noncomputable def value (N s : ℕ) := pack (channel N s false) (channel N s true)

theorem gainBudget (hn : 2 ≤ N) (s : ℕ) :
    Safe.total N s * allowance N s + Safe.total N s * allowance N s ≤
      17/16 * stepSize (workBits N) := by
  have hc : 94*stepSize (coeffBits N) ≤ wideTol N s := by
    have hk : (1:ℝ) ≤ N.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
    have ht := totalPos N s
    have hm : 0 ≤ margin N s := by unfold margin stepSize; positivity
    refine (coeffBudget hn s).trans ((div_le_self hm hk).trans ?_)
    exact le_add_of_nonneg_left (tolPos N s).le
  have hc' : stepSize (coeffBits N) ≤ 1/2*wideTol N s := by
    have hp : 0 ≤ stepSize (coeffBits N) := by unfold stepSize; positivity
    linarith only [hc,hp]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left hc' (totalPos N s),wideGain N s]

theorem channelError (hn : 2^32 ≤ N) (hs : s < grid N) (w : Bool) :
    ‖channel N s w - pruned N w s‖ ≤ Safe.total N s * allowance N s := by
  unfold channel pruned Safe.keys
  rw [← sum_sub_distrib,Safe.total,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum
    (fun _ hj => contributionError hn hs (mem_filter.mp hj).1 w))

theorem valueError (hn : 2^32 ≤ N) (hs : s < grid N) :
    ‖value N s - prunedData N s‖ ≤ 17/16 * stepSize (workBits N) := by
  rw [value,prunedData,pack,pack,add_sub_add_comm,← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  exact (add_le_add (channelError hn hs false) (channelError hn hs true)).trans
    (gainBudget (by omega) s)

end Rectangles.Analysis.Digits.Fast.Signal
