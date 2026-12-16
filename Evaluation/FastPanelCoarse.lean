import FastPanelStability

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

theorem factorBit (N : ℕ) (b : Bool) : factor b N.sqrt ≤ 2^(5*share N) := by
  unfold factor
  split
  · exact smallRoot N
  · exact Nat.one_le_pow _ _ (by decide)

theorem residual (hn : 2^32 ≤ N) (g : ℕ) (b : Bool) (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (he : N.sqrt * ‖x-c‖ ≤ stepSize (coarse N)) :
    ‖value N b x - evaluate (terms g) (coeff N b c) (x-c)‖ ≤
      stepSize (g*precision N)/4 := by
  refine (coarseError (by omega : 0 < N) b hc hx _).trans ?_
  have h := pow_le_pow_left₀ (by positivity) he (terms g)
  rw [powerStep] at h
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
    (scaled (factorBit N b) (sufficient hn g))

noncomputable def decoded (B : ℕ) (A : Chart) (i j : ℕ) (b : Bool) (k : ℕ) :=
  unpack B (get A i j b k)

theorem used (hn : 2^32 ≤ N) (g : ℕ) (b : Bool)
    (hi : i < side N (coarse N)) (hj : j < cols N (coarse N)) (hx : ‖x‖ ≤ 1)
    (he : N.sqrt * ‖x-center N (coarse N) i j‖ ≤ stepSize (coarse N))
    {B : ℕ} (hb : places N g ≤ B) :
    ‖value N b x -
        evaluate (terms g) (decoded B (build N (terms g) B) i j b)
          (x-center N (coarse N) i j)‖ ≤ stepSize (g*precision N) / 2 := by
  let c := center N (coarse N) i j
  let v := decoded B (build N (terms g) B) i j b
  have hd : ∀ k < terms g, ‖coeff N b c k - v k‖ ≤ stepSize B := by
    intro k hk
    rw [norm_sub_rev]
    exact stored (by omega : 2 ≤ N) hi hj hk b B
  have hr := residual hn g b (disk _ _ _) hx he
  have hv := changed hd (smallGap (by omega : 0 < N) he)
  have ht := (mul_le_mul_of_nonneg_left (finer hb) (Nat.cast_nonneg (terms g))).trans
    (extraStep (g*precision N) (terms g))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hr (hv.trans ht)).trans_eq (by ring))

end Rectangles.Analysis.Digits.Fast.Panel
