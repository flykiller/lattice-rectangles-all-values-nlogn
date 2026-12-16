import FastExactSource

namespace Rectangles.Analysis.Digits.Fast.Exact
open Line Line.Fixed Safe Finset Far Line.ZTransform
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open Spread Spread.TwoPass
open scoped Classical
attribute [local irreducible] row
variable {s : Source} {k : ℤ}
theorem entryNorm (hn : 2^32 ≤ N) (w : Bool) (hs : s ∈ Spread.sources N)
    (hk : k ∈ Spread.nodes (wideWidth N)) (j : ℕ) :
    let H := bitsIn N
    ‖unpack (H+(H+H)) (termAt (MainFFT.len N) H (wideWidth N) (Transfer.packet N (row N w) s) k j)‖ ≤
      2^(TwoPass.loss N) := by
  intro H
  have hn' : 2 ≤ N := by omega
  let t := wideWidth N
  let u := Transfer.packet N (row N w) s
  obtain ⟨hd,_,hx⟩ := Transfer.packetPosition hs (row N w)
  rw [termAt]
  split
  · let z := atIndex H t (buildPair H t (u.a%u.d) u.d) k
    let l := TwoPass.value (H+H) z
    have he : |l - wideLag N s k| ≤ 2^(12*t+2)*stepSize H := by
      rw [wideLag,← hx]
      exact pairError hk H hd (Int.emod_nonneg _ hd.ne') (Int.emod_lt_of_pos _ hd).le
    have hw : |wideLag N s k| ≤ 2^(12*t+2) :=
      (lagCap N s hk).trans (pow_le_pow_right₀ (by norm_num) (by unfold t; omega))
    have hz : unpack (H+H) (z,0) = (l:ℂ) := by
      apply Complex.ext <;> simp only [unpack,l,TwoPass.value,Complex.ofReal_re,Complex.ofReal_im,Int.cast_zero,zero_div]
    have hl : |l| ≤ 2^(12*t+2+1) := by
      have ha := abs_sub_le l (wideLag N s k) 0
      rw [sub_zero,sub_zero] at ha
      rw [pow_succ]
      linarith only [ha,hw,he.trans (mul_le_of_le_one_right (by positivity) (stepSmall H))]
    rw [timesEq,hz,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul (Transfer.shiftedBound hn' w (rowOK hn w) hs) hl (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [← pow_add,show 3*precision N+13+(12*t+2+1) = TwoPass.loss N by unfold TwoPass.loss t; omega]
  · rw [unpackZero,norm_zero]; positivity

-- Any subset of the source-node pairs, including each prefix of the scatter.
noncomputable def keptBucket (N : ℕ) (w : Bool) (j : ℕ) (keep : Source → ℤ → Bool) : VecZ :=
  ∑ s ∈ Spread.sources N, ∑ k ∈ Spread.nodes (wideWidth N),
    if keep s k then termAt (MainFFT.len N) (bitsIn N) (wideWidth N) (Transfer.packet N (row N w) s) k j else 0

theorem partialFits (hn : 2^32 ≤ N) (w : Bool) (j : ℕ) (keep : Source → ℤ → Bool) :
    fits (113*precision N+1642) (keptBucket N w j keep) := by
  have hn' : 2 ≤ N := by omega
  let H := bitsIn N
  apply signedCap (B:=H+(H+H)) (c:=TwoPass.guard N)
  · have hs : ((Spread.sources N).card:ℝ) ≤ 2^(precision N+4) := by
      rw [pow_add]
      exact_mod_cast (show (Spread.sources N).card ≤ 2^precision N*2^4 by
        have := sourcesBound N; have := precisionBound N; omega)
    have hk : ((Spread.nodes (wideWidth N)).card:ℝ) ≤ 2^(precision N+6) := by
      rw [nodeCount,pow_add]
      have hp : precision N < 2^precision N := Nat.lt_two_pow_self
      have hw := (widthBounds hn').2
      exact_mod_cast (show 2*wideWidth N ≤ 2^precision N*2^6 by unfold wideWidth; omega)
    rw [keptBucket,unpackSum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _s ∈ Spread.sources N, ∑ _k ∈ Spread.nodes (wideWidth N), (2:ℝ)^TwoPass.loss N := by
        apply sum_le_sum
        intro s hs'
        rw [unpackSum]
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro k hk'
        split
        · exact entryNorm hn w hs' hk' j
        · rw [unpackZero,norm_zero]; positivity
      _ ≤ 2^(precision N+4)*(2^(precision N+6)*2^TwoPass.loss N) := by
        rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
        gcongr
      _ = _ := by
        rw [← pow_add,← pow_add,
          show precision N+4+(precision N+6+TwoPass.loss N) = TwoPass.guard N by unfold TwoPass.guard TwoPass.loss; omega]
  · have hi := inputWidth hn'
    have hw := (widthBounds hn').2
    unfold H TwoPass.guard wideWidth
    omega

theorem rawFits (hn : 2^32 ≤ N) (w : Bool) (hj : j < MainFFT.len N) :
    fits (113*precision N+1642) (load (TwoPass.raw N (bitsIn N) (Transfer.packet N (row N w))).data j) := by
  rw [(scatterSpec N (bitsIn N) (Transfer.packet N (row N w))).2.2 j hj]
  simpa only [keptBucket,ite_true,reduceCtorEq] using partialFits hn w j (fun _ _ => true)

end Rectangles.Analysis.Digits.Fast.Exact
