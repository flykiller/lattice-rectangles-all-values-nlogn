import Amp
noncomputable section
namespace Rectangles.Analysis.Safe
open Poles Geometry Finset Radix Spread
variable {N k : ℕ}

def levels (N : ℕ) := Nat.clog 2 ((3*N+1)/2+1)
def amplitude (N : ℕ) := 15*(grid N:ℝ)^3
def guardBits (N : ℕ) := 4 + levels N * 3
def workBits (N : ℕ) := max (places N + Nat.clog 2 (levels N+1)) (4+levels N) + guardBits N
def scaleOut (N k : ℕ) := ((grid N : ℂ) * (boosted N : ℂ)^k)⁻¹
def recoverFFT (N : ℕ) (y : ℕ → ℂ) (k : ℕ) :=
  scaleOut N k * fft (workBits N) (levels N) (root (grid N))⁻¹ y k

theorem rawBound (N : ℕ) :
    Radix.growth (workBits N) (levels N) * (amplitude N + 1) * stepSize (workBits N) ≤
    grid N * stepSize (places N) := by
  have h : amplitude N + 1 ≤ (2:ℝ)^guardBits N := by
    unfold amplitude guardBits
    rw [pow_add,pow_mul,show (grid N:ℝ) = 2^levels N by simp [grid,levels]]
    linarith only [one_le_pow₀ (n := 3) (one_le_pow₀ (n := levels N) (by norm_num : (1:ℝ) ≤ 2))]
  have hl : levels N ≤ workBits N := by unfold workBits; omega
  have hd : (levels N:ℝ)+1 ≤ 2^Nat.clog 2 (levels N+1) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (levels N+1)
  have he : stepSize (workBits N) ≤ stepSize (places N+Nat.clog 2 (levels N+1)+guardBits N) :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold workBits; omega))
  rw [Radix.growth,ite_eq_left hl,show (grid N:ℝ) = 2^levels N by simp [grid,levels]]
  refine (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left hd (by positivity)) h (by unfold amplitude; positivity)
    (by positivity)) he (by unfold stepSize; positivity) (by positivity)).trans_eq ?_
  rw [stepSize,stepSize,pow_add,pow_add]
  field_simp

set_option maxHeartbeats 800000 in
theorem scaledBound (hN : 2 ≤ N) (hk : k ≤ N) (y : ℕ → ℂ)
    (hy : ∀ i < grid N, ‖y i - prunedData N i‖ ≤ stepSize (workBits N)) :
    ‖recoverFFT N y k - invert N (prunedData N) k‖ ≤ 1/16 := by
  have hm : 0 < grid N := by have := (gridBounds N hN).1; omega
  have hz := primitiveRoot hm
  have hn : ‖(root (grid N))⁻¹‖ = 1 := by rw [norm_inv,hz.norm'_eq_one hm.ne',inv_one]
  have hp : (root (grid N))⁻¹ ^ grid N = 1 := by rw [inv_pow,hz.pow_eq_one,inv_one]
  have hx (i : ℕ) (_hi : i < grid N) : ‖prunedData N i‖ ≤ amplitude N :=
    pointBound hN i
  have he := (Radix.error (workBits N) (levels N) (x := prunedData N) (y := y) (z := (root (grid N))⁻¹)
    (A := amplitude N) (by unfold amplitude; positivity) hn hp hx hy k).trans (rawBound N)
  have eq : invert N (prunedData N) k =
      scaleOut N k * Radix.dft (levels N) (root (grid N))⁻¹ (prunedData N) k := by
    unfold invert recoverAt scaleOut Radix.dft
    congr 1
    apply sum_congr rfl
    intro i _
    rw [div_eq_mul_inv,inv_pow,inv_pow,← pow_mul,← pow_mul,mul_comm i k]
  obtain ⟨hl,hu⟩ : 0 < boosted N ∧ boosted N < 1 := radiusUnit _ _ hm
  rw [recoverFFT,eq,← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans ?_
  rw [scaleOut,norm_inv,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hl,Complex.norm_natCast]
  have hr := inv_anti₀ (pow_pos hl N) (pow_le_pow_of_le_one hl.le hu.le hk)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hr
    (show 0 ≤ stepSize (places N) by unfold stepSize; positivity)).trans (placesError N))
  field_simp

def assembled (N : ℕ) (main y : ℕ → ℂ) (k : ℕ) :=
  quant (places N) (main k + recoverFFT N y k)

theorem fastCertificate (hN : 2 ≤ N) (main y : ℕ → ℂ)
    (hr : ∀ i, 0 < i → i ≤ N → ‖main i - wideSpreadMain N i‖ ≤ 1/16)
    (hy : ∀ i < grid N, ‖y i - prunedData N i‖ ≤ stepSize (workBits N))
    {n : ℕ} (hn : n ≤ N) :
    countFrom N (assembled N main y) n = ((rectangles n).card : ℤ) := by
  refine (Rectangles.Analysis.countCorrect _ ?_ n hn).trans (formulaCounts hn)
  intro k hk hu
  have hw := (wideSpreadBound hN hk hu).trans (wideMargin hN)
  rw [jointMainEq,mainPolesEq] at hw
  have hm := (norm_sub_le_norm_sub_add_norm_sub _ (wideSpreadMain N k) _).trans
    (add_le_add (hr k hk hu) hw)
  have hi := (norm_sub_le_norm_sub_add_norm_sub _ (invert N (prunedData N) k) _).trans
    (add_le_add (scaledBound hN hu y hy) ((safeStable hN hu _ (safeData N)).trans (prunedLoss hN)))
  let v := main k + recoverFFT N y k
  have hv : ‖v - safeEstimate N k‖ ≤ (1/16 + 1/32) + (1/16 + 1/16) := by
    unfold v safeEstimate
    rw [add_sub_add_comm]
    exact norm_add_le_of_le hm hi
  refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ v _) ?_
  refine lt_of_le_of_lt (add_le_add ((quantBound (places N) v).trans (placesStep N))
    ((norm_sub_le_norm_sub_add_norm_sub _ (safeEstimate N k) _).trans
    (add_le_add hv (safePackedBound hN hu)))) ?_
  norm_num

def fastCount (N n : ℕ) :=
  if 2 ≤ N then countFrom N (assembled N (rounded N (wideSpreadMain N))
    (fun i => quant (workBits N) (prunedData N i))) n else 0

theorem fastCountCorrect {n : ℕ} (hn : n ≤ N) :
    fastCount N n = ((rectangles n).card : ℤ) := by
  unfold fastCount
  split
  · exact fastCertificate (by assumption) _ _ (fun i _ _ =>
      (quantBound (places N) _).trans (placesStep N)) (fun _ _ => quantBound _ _) hn
  · rw [← countCorrect hn, count, ite_eq_right (by assumption)]

theorem levelsBound (N : ℕ) : levels N ≤ precision N + 1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_succ]
  have hp : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
  omega

/-- Keeping the correlation between the transform length and the radius
gives a linear estimate for the correction transform. -/
theorem workSharp (N : ℕ) : 500*workBits N ≤ 2197*precision N+30180 := by
  have hp : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
  have hm := gridAll N
  have hx := (exponentSandwich N).2
  have ht (a : ℕ) (ha : 126*N ≤ a*grid N) :
      125*exponentBits N ≤ a*(2*precision N+69)+124 := by
    have hu := Nat.mul_le_mul_left (2*precision N+69) ha
    by_contra! h
    have hl := Nat.mul_le_mul_right (grid N)
      (show a*(2*precision N+69)+125 ≤ 125*exponentBits N by omega)
    nlinarith only [hl,hx,hu]
  have hd := levelsBound N
  have htiny : 20*Nat.clog 2 (levels N+1) ≤ precision N+100 := by
    have hu : Nat.clog 2 (levels N+1) ≤ precision N/20+5 := by
      apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      rw [pow_add]
      have := Nat.lt_two_pow_self (n:=precision N/20)
      omega
    omega
  unfold workBits guardBits places
  by_cases h : levels N ≤ precision N
  · have := ht 84 (by omega)
    omega
  · have hq : 2*N ≤ grid N := by
      change 2*N ≤ 2^levels N
      rw [show levels N = precision N+1 by omega,pow_succ]
      omega
    have := ht 63 (by omega)
    omega

open Real in
theorem bitsLinear (_hN : 2 ≤ N) : workBits N ≤ 5 * precision N + 60 := by
  have := workSharp N
  omega

#print axioms fastCountCorrect
end Rectangles.Analysis.Safe
