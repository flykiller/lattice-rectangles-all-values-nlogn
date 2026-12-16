import FastSignalBlend

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def cutoff (K j : ℕ) := if j ≤ K then j-1 else 0

def first (T : Direct.Four) (K s j : ℕ) : Pairing Series.Fraction :=
  Direct.query T s 1 (cutoff K j)

def second (T : Direct.Four) (K s j : ℕ) : Pairing Series.Fraction :=
  Direct.query T s (max 1 (j-K)) ((j-1)/2)

noncomputable def interpret (f : Pairing Series.Fraction) : Pairing ℂ :=
  fun a b => Series.val (f a b)

theorem leftLimit (K j : ℕ) : cutoff K j ≤ K := by
  unfold cutoff
  split <;> omega

theorem rightLimit (hj : j ∈ indices K) : (j-1)/2 ≤ K := by
  have := mem_Ico.mp hj
  omega

theorem firstAccurate (hn : 2^32 ≤ N) (hs : s < grid N) (j : ℕ) (w p : Bool) :
    let a := first (RadialNode.prepare N) N.sqrt s j w p
    0 < a.den ∧ ‖Series.val a - exactLeft N s j w p‖ ≤ allowance N s := by
  have h : exactLeft N s j w p =
      sums (balanced N) (targetRow N s w p) 1 (cutoff N.sqrt j) := by
    unfold exactLeft left cutoff
    split
    · rfl
    · rw [sums,Tree.exactInterval _ _ Nat.one_pos,Icc_eq_empty_of_lt Nat.one_pos,sum_empty]
  rw [h]
  exact intervalError hn hs (le_refl 1) (leftLimit _ _) _ _

theorem secondAccurate (hn : 2^32 ≤ N) (hs : s < grid N) (hj : j ∈ indices N.sqrt)
    (w p : Bool) :
    let a := second (RadialNode.prepare N) N.sqrt s j w p
    0 < a.den ∧ ‖Series.val a - exactRight N s j w p‖ ≤ allowance N s :=
  intervalError hn hs (le_max_left _ _) (rightLimit hj) _ _

noncomputable def contribution (N s j : ℕ) (w : Bool) :=
  blend N.sqrt j (dVal N (safePoint N s) j) (dDot N (safePoint N s) j) w
    (interpret (first (RadialNode.prepare N) N.sqrt s j))
    (interpret (second (RadialNode.prepare N) N.sqrt s j))

theorem contributionError (hn : 2^32 ≤ N) (hs : s < grid N) (hj : j ∈ indices N.sqrt)
    (w : Bool) :
    ‖contribution N s j w - treeQuery (balanced N) N w (safePoint N s) j‖ ≤
      amp N s j * allowance N s := by
  rw [← blendExact]
  exact blendError (allowancePos _ _) _ _ _ _ w (fun a b => (firstAccurate hn hs j a b).2)
    (fun a b => (secondAccurate hn hs hj a b).2)

end Rectangles.Analysis.Digits.Fast.Signal
