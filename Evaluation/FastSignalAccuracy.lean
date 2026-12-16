import FastSignalTerm

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {g : ℕ}
def slack (N : ℕ) := halfBits (precision N)+5
def bits (N : ℕ) := workBits N + slack N
def accuracy : ℕ := 18

def term (N g : ℕ) (T : Tables) (s j : ℕ) := (sampleTerm N g T s j).eval (bits N)

theorem enough (hn : 2^32 ≤ N) (hg : accuracy ≤ g) :
    bits N + (10*precision N+halfBits (precision N)+6) ≤ g*precision N := by
  have hp := largePrecision hn
  apply le_trans _ (Nat.mul_le_mul_right _ hg)
  have := workSharp N
  unfold bits slack halfBits accuracy
  omega

theorem termError (hn : 2^32 ≤ N) (hs : s < grid N) (hj : j ∈ keys N s) (hg : accuracy ≤ g) :
    ‖unpack (bits N) (term N g (tables N g) s j) - target N s j‖ ≤ stepSize (bits N) :=
  ((termStable hn hs hj g).tracked _ (enough hn hg)).accurate _ le_rfl

theorem cardinality (N s : ℕ) : (keys N s).card ≤ 2^(halfBits (precision N)+1) := by
  unfold Safe.keys indices
  apply (card_filter_le _ _).trans
  rw [Nat.card_Ico]
  exact (Nat.sub_le _ _).trans (twiceRoot N)

theorem room (N s : ℕ) : (keys N s).card * stepSize (bits N) ≤ stepSize (workBits N)/16 := by
  have he : (((keys N s).card : ℕ):ℝ) ≤ (2:ℝ)^(halfBits (precision N)+1) := by
    exact_mod_cast cardinality N s
  apply (mul_le_mul_of_nonneg_right he (by unfold stepSize; positivity : 0 ≤ stepSize (bits N))).trans
  rw [bits,slack,stepSize,stepSize,pow_succ,pow_add,pow_add]
  field_simp
  norm_num

theorem totalError (hn : 2^32 ≤ N) (hs : s < grid N) (hg : accuracy ≤ g) :
    ‖unpack (bits N) (∑ j ∈ keys N s, term N g (tables N g) s j) - value N s‖ ≤
      stepSize (workBits N)/16 := by
  have he : value N s = ∑ j ∈ keys N s, target N s j := by
    simp only [value,channel,target,pack,sum_add_distrib,← sum_mul]
  rw [unpackSum,he,← sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((sum_le_sum
    (fun j hj => termError hn hs hj hg)).trans (by rw [sum_const,nsmul_eq_mul]; exact room N s))

end Rectangles.Analysis.Digits.Fast.Signal
