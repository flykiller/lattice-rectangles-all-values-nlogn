import FastExactPipeline

namespace Rectangles.Analysis.Digits.Fast.Exact
open Line Line.Fixed Safe Finset Far Line.ZTransform
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def term (N s j : ℕ) := Signal.term N Signal.accuracy (Signal.tables N Signal.accuracy) s j

theorem termNorm (hn : 2^32 ≤ N) (hs : s < grid N) (hj : j ∈ keys N s) :
    ‖unpack (Signal.bits N) (term N s j)‖ ≤ 2^(5*precision N+1) := by
  have t := Signal.termStable hn hs hj Signal.accuracy
  have h := (t.tracked _ (Signal.enough hn le_rfl)).bounded
  have hh : ‖Signal.target N s j‖ ≤ 2^(5*precision N : ℕ) :=
    h.trans (by exact_mod_cast t.size)
  have he := (Signal.termError hn hs hj le_rfl).trans (stepSmall _)
  rw [pow_succ,mul_two]
  exact (norm_le_norm_sub_add _ (Signal.target N s j)).trans
    (add_le_add (he.trans (one_le_pow₀ (by norm_num))) hh)

theorem partialNorm (hn : 2^32 ≤ N) (hs : s < grid N) {S : Finset ℕ} (ht : S ⊆ keys N s) :
    ‖unpack (Signal.bits N) (∑ j ∈ S, term N s j)‖ ≤ 2^(5*precision N+Signal.halfBits (precision N)+2) := by
  rw [unpackSum]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun j hj => termNorm hn hs (ht hj))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have h : (S.card:ℝ) ≤ 2^(Signal.halfBits (precision N)+1) := by
    exact_mod_cast (card_le_card ht).trans (Signal.cardinality N s)
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq
  rw [← pow_add]
  congr 1
  omega

theorem partialWidth (hn : 2^32 ≤ N) (hs : s < grid N) {S : Finset ℕ} (ht : S ⊆ keys N s) :
    Fixed.fits (13*precision N) (∑ j ∈ S, term N s j) := by
  refine signedCap (partialNorm hn hs ht) ?_
  have h := workSharp N
  have hh := Signal.largePrecision hn
  unfold Signal.bits Signal.slack Signal.halfBits
  omega

theorem singleWidth (hn : 2^32 ≤ N) (hs : s < grid N) (hj : j ∈ keys N s) :
    Fixed.fits (13*precision N) (term N s j) := by
  simpa only [sum_singleton] using partialWidth hn hs (singleton_subset_iff.mpr hj)

end Rectangles.Analysis.Digits.Fast.Exact
