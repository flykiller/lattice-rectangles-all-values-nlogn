import FastPanelWidths

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {g B : ℕ}

noncomputable def localValue (N g B i j : ℕ) (b : Bool) (x : ℂ) :=
  evaluate (shorter g) (decoded B (layer N g B) i j b) (x-target N i j)

theorem localError (hn : 2^32 ≤ N) (hi : i < side N (fine N)) (hj : j < cols N (fine N))
    (b : Bool) (hx : ‖x‖ ≤ 1) (hz : N.sqrt * ‖x-target N i j‖ ≤ stepSize (fine N))
    (hb : places N g ≤ B) :
    ‖value N b x - localValue N g B i j b x‖ ≤ stepSize (g*precision N) := by
  let a := decoded B (layer N g B) i j b
  have he : ∀ k < shorter g, ‖shifted N g i j b k - a k‖ ≤ stepSize B := by
    intro k hk
    rw [norm_sub_rev]
    exact layerError hn hi hj hk b B
  have h := changed he (smallGap (by omega : 0 < N) hz)
  have hc := (mul_le_mul (Nat.cast_le.mpr (lengths g).1) (finer hb)
    (small _) (Nat.cast_nonneg _)).trans (extraStep (g*precision N) (terms g))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (transferError hn g i j b hx hz) (h.trans hc)).trans_eq (by ring))

noncomputable def sample (N g B s j : ℕ) (b : Bool) :=
  localValue N g B (row N (fine N) j) (col N (fine N) s j) b (safePoint N s^j)

theorem sampleError (hn : 2^32 ≤ N) (hj : j ∈ indices N.sqrt) (ha : active N s j)
    (b : Bool) (hb : places N g ≤ B) :
    ‖value N b (safePoint N s^j) - sample N g B s j b‖ ≤ stepSize (g*precision N) := by
  obtain ⟨hl,hr,_,hx,hz⟩ := site hn hj ha (fine N)
  exact localError hn hl hr b hx hz hb

theorem digitsNeeded (N g : ℕ) :
    weightBits N (terms g) (coarseScale N g (places N g)) ≤
      (g+extra (terms g)+originWidth g+terms g+14)*precision N := by
  apply (allDigits N g _).trans
  unfold places
  have h := Nat.le_mul_of_pos_right (extra (terms g)) (RegularCount.precisionPos N)
  simp only [Nat.add_mul]
  omega

end Rectangles.Analysis.Digits.Fast.Panel
