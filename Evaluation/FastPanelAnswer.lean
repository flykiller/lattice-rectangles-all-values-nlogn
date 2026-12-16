import FastPanelQuery

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {g B H : ℕ}

theorem pointError (hn : 2^32 ≤ N) (hj : j ∈ indices N.sqrt) (ha : active N s j)
    (b : Bool) (g : ℕ) : ‖value N b (safePoint N s^j) - answer N g s j b‖ ≤
      stepSize (g*precision N)/4*3 := by
  obtain ⟨_,_,_,hx,hz⟩ := site hn hj ha (fine N)
  exact transferError hn g _ _ b hx hz

theorem queryTracked (hn : 2^32 ≤ N) (hj : j ∈ indices N.sqrt) (ha : active N s j)
    (b : Bool) (hb : preload N g B ≤ H) :
    Tracked B (query N g H (prepare N g H) s j b) (answer N g s j b) := by
  obtain ⟨_,_,_,_,hz⟩ := site hn hj ha (fine N)
  unfold query answer evaluate
  apply Tracked.sum (H := B+extra (shorter g)) _ le_rfl
  intro k hk
  unfold preload at hb
  have he := changeRead hn hj ha (B := needed N g B+4*shorter g) hb
  have hv := he.pow (B := needed N g B) (j := k) rfl
    (smallGap (by omega : 0 < N) hz) (by omega)
  have hc := tap hn hj ha hk b (show needed N g B+2 ≤ H by omega)
  exact hc.product hv (by simp only [needed,tapped,limit,Tracked.powerBound,le_refl])

def calculate (N g B H : ℕ) (C : Cache) (s j : ℕ) : Twin :=
  Line.both (fun b ↦ (query N g H C s j b).eval B)

theorem queryError (hn : 2^32 ≤ N) (hj : j ∈ indices N.sqrt) (ha : active N s j)
    (b : Bool) (hb : preload N g B ≤ H) (ht : g*precision N+2 ≤ B) :
    ‖unpack B ((query N g H (prepare N g H) s j b).eval B) - value N b (safePoint N s^j)‖ ≤
      stepSize (g*precision N) := by
  have he := (queryTracked hn hj ha b hb).accurate B le_rfl
  have hs : stepSize B ≤ stepSize (g*precision N)/4 := by
    simpa only [Nat.cast_one,one_mul] using
      scaled (show 1 ≤ 2^0 by decide) (by simpa only [Nat.add_zero] using ht :
        g*precision N+0+2 ≤ B)
  have hd := pointError hn hj ha b g
  rw [norm_sub_rev] at hd
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (he.trans hs) hd).trans_eq (by ring))

end Rectangles.Analysis.Digits.Fast.Panel
