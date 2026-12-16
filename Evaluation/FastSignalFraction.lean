import FastSignalMultipliers
import CachedRanges

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def fraction (N : ℕ) (f : Series.Fraction) : Digits.Code :=
  ⟨4*(N/16)^2,fun i => (Fixed.nearest (f.re*2^i) f.den,Fixed.nearest (f.im*2^i) f.den)⟩

theorem fractionRounded {f : Series.Fraction} (hf : 0 < f.den) (i : ℕ) :
    (fraction N f).eval i = encode i (Series.val f) := by
  simp only [fraction,encode,Series.val,nearestEq _ _ hf,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,div_mul_eq_mul_div]

theorem allowanceBound (N s : ℕ) : allowance N s ≤ 2 := by
  have hp := totalPos N s
  have he := stepSmall (workBits N)
  have he' := stepSmall (coeffBits N)
  have ht : tolerance N s ≤ 1/16 := by
    unfold tolerance
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hm : margin N s ≤ 1/16 := by
    unfold margin
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold allowance wideTol
  linarith

theorem sourceBound (hn : 2^32 ≤ N) (s : ℕ) (hj : 0 < j) (hu : j ≤ N.sqrt) (w : Bool) :
    ‖Far.source N s w j‖ ≤ ((N/16:ℕ):ℝ)^2 * (1/(j:ℝ)^2) := by
  obtain ⟨hl,hh⟩ := radialCap (N:=N) (by omega) s hj
  have hc := smallDivisor hn hj hu
  have hN : 2 ≤ N := by omega
  have ht := unit hN s hj
  rw [norm_pow,(pointNorm hN s).1] at ht
  have he : 1 ≤ geomCap N j := by
    have hz : 0 < boosted N ∧ boosted N < 1 := radiusUnit _ _ (gridAll N).1
    rw [geomCap,one_le_inv₀ (by linarith)]
    exact sub_le_self _ (pow_nonneg hz.1.le _)
  have hb : (geomCap N j)^2 ≤ ((N/16:ℕ):ℝ)^2 * (1/(j:ℝ)^2) :=
    (pow_le_pow_left₀ (by linarith) hc 2).trans_eq (by ring)
  cases w
  · exact hl.trans ((le_self_pow₀ he (by decide : 2 ≠ 0)).trans hb)
  · exact hh.trans hb

theorem intervalSize (hn : 2^32 ≤ N) (s : ℕ) (hl : 1 ≤ l) (hr : r ≤ N.sqrt) (w p : Bool) :
    ‖sums (balanced N) (targetRow N s w p) l r‖ ≤ ((N/16:ℕ):ℝ)^2 * 2 := by
  rw [sums,Tree.exactInterval _ _ hl]
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hsub : Icc l r ⊆ indices N.sqrt := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ Icc l r, ((N/16:ℕ):ℝ)^2 * (1/(i:ℝ)^2) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨ht,hu⟩ := mem_Icc.mp hi
      rw [targetRow,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (wtBound N p (hu.trans hr))).trans
        (sourceBound hn s (hl.trans ht) (hu.trans hr) w)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (Far.reciprocalSquare _ hk)

theorem fractionStable (hn : 2^32 ≤ N) (hs : s < grid N) (hl : 1 ≤ l) (hr : r ≤ N.sqrt)
    (w p : Bool) (H : ℕ) :
    let a := Direct.query (RadialNode.prepare N) s l r w p
    Stable (precision N) H (2*precision N-6) 0 (fraction N a) (Series.val a) := by
  intro a
  obtain ⟨hd,he⟩ := intervalError hn hs hl hr w p
  apply Stable.ofGood (digitsLarge hn)
  · refine ⟨?_,fun i => ?_⟩
    · change ‖Series.val a‖ ≤ ((4*(N/16)^2:ℕ):ℝ)
      apply (norm_le_norm_sub_add _ (sums (balanced N) (targetRow N s w p) l r)).trans
      apply (add_le_add (he.trans (allowanceBound _ _))
        (intervalSize hn s hl hr w p)).trans
      rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
      have h : (1:ℝ) ≤ ((N/16:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ N/16 by omega)
      linarith only [one_le_pow₀ (n:=2) h]
    · rw [fractionRounded hd]
      exact encodeBound _ _
  · have hp := largePrecision hn
    change 4*(N/16)^2 ≤ _
    refine (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (capBits hn) 2)).trans_eq ?_
    rw [← pow_mul,show (4:ℕ) = 2^2 by decide,← pow_add]
    congr 1
    omega

end Rectangles.Analysis.Digits.Fast.Signal
