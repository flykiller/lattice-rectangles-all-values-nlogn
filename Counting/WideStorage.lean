import WideFront

noncomputable section
namespace Rectangles.Analysis.Spread.TwoPass
open Line Line.Fixed Line.ZTransform Finset Safe
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N j : ℕ} {s : Source} {k : ℤ}

theorem packetFits (hn : 2 ≤ N) (w : Bool) (hs : s ∈ Spread.sources N) :
    fits (35*precision N+473) (packet N w s).z :=
  signedCap (shiftedBound hn w hs) (by have := inputWidth hn; omega)

theorem termNorm (hn : 2 ≤ N) (w : Bool) (hs : s ∈ Spread.sources N)
    (hk : k ∈ nodes (wideWidth N)) (j : ℕ) :
    let H := bitsIn N
    ‖unpack (H+(H+H)) (termAt (MainFFT.len N) H (wideWidth N) (packet N w s) k j)‖ ≤
      2^(loss N) := by
  intro H
  let t := wideWidth N
  let u := packet N w s
  obtain ⟨hd,_,hx⟩ := packetPosition hs w
  rw [termAt]
  split
  · let z := atIndex H t (buildPair H t (u.a%u.d) u.d) k
    let l := value (H+H) z
    have he : |l - wideLag N s k| ≤ 2^(12*t+2)*stepSize H := by
      rw [wideLag,← hx]
      exact pairError hk H hd (Int.emod_nonneg _ hd.ne') (Int.emod_lt_of_pos _ hd).le
    have hw : |wideLag N s k| ≤ 2^(12*t+2) :=
      (lagCap N s hk).trans (pow_le_pow_right₀ (by norm_num) (by unfold t; omega))
    have hz : unpack (H+H) (z,0) = (l:ℂ) := by
      apply Complex.ext <;> simp only [unpack,l,value,Complex.ofReal_re,Complex.ofReal_im,Int.cast_zero,zero_div]
    have hl : |l| ≤ 2^(12*t+2+1) := by
      have ha := abs_sub_le l (wideLag N s k) 0
      rw [sub_zero,sub_zero] at ha
      rw [pow_succ]
      linarith only [ha,hw,he.trans (mul_le_of_le_one_right (by positivity) (stepSmall H))]
    rw [timesEq,hz,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul (shiftedBound hn w hs) hl (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [← pow_add,show 3*precision N+13+(12*t+2+1) = loss N by unfold loss t; omega]
  · rw [unpackZero,norm_zero]; positivity

-- Any subset of the source-node pairs, including each prefix of the scatter.
def partialBucket (N : ℕ) (w : Bool) (j : ℕ) (keep : Source → ℤ → Bool) : VecZ :=
  ∑ s ∈ Spread.sources N, ∑ k ∈ nodes (wideWidth N),
    if keep s k then termAt (MainFFT.len N) (bitsIn N) (wideWidth N) (packet N w s) k j else 0

theorem partialFits (hn : 2 ≤ N) (w : Bool) (j : ℕ) (keep : Source → ℤ → Bool) :
    fits (113*precision N+1642) (partialBucket N w j keep) := by
  let H := bitsIn N
  apply signedCap (B:=H+(H+H)) (c:=guard N)
  · have hs : ((Spread.sources N).card:ℝ) ≤ 2^(precision N+4) := by
      rw [pow_add]
      exact_mod_cast (show (Spread.sources N).card ≤ 2^precision N*2^4 by
        have := sourcesBound N; have := precisionBound N; omega)
    have hk : ((nodes (wideWidth N)).card:ℝ) ≤ 2^(precision N+6) := by
      rw [nodeCount,pow_add]
      have hp : precision N < 2^precision N := Nat.lt_two_pow_self
      have hw := (widthBounds hn).2
      exact_mod_cast (show 2*wideWidth N ≤ 2^precision N*2^6 by unfold wideWidth; omega)
    rw [partialBucket,unpackSum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _s ∈ Spread.sources N, ∑ _k ∈ nodes (wideWidth N), (2:ℝ)^loss N := by
        apply sum_le_sum
        intro s hs'
        rw [unpackSum]
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro k hk'
        split
        · exact termNorm hn w hs' hk' j
        · rw [unpackZero,norm_zero]; positivity
      _ ≤ 2^(precision N+4)*(2^(precision N+6)*2^loss N) := by
        rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
        gcongr
      _ = _ := by
        rw [← pow_add,← pow_add,
          show precision N+4+(precision N+6+loss N) = guard N by unfold guard loss; omega]
  · have hi := inputWidth hn
    have hw := (widthBounds hn).2
    unfold H guard wideWidth
    omega

theorem rawFits (hn : 2 ≤ N) (w : Bool) (hj : j < MainFFT.len N) :
    fits (113*precision N+1642) (load (raw N (bitsIn N) (packet N w)).data j) := by
  rw [(scatterSpec N (bitsIn N) (packet N w)).2.2 j hj]
  simpa only [partialBucket,ite_true,reduceCtorEq] using partialFits hn w j (fun _ _ => true)

end Rectangles.Analysis.Spread.TwoPass
