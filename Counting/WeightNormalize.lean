import WeightSum

namespace Rectangles.Analysis.WindowDigits
open Line Line.Fixed Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
variable {N i : ℕ}

theorem largeTotal (hn : 2 ≤ N) (B : ℕ) :
    16*(N:ℝ)*2^B ≤ total N.sqrt (traceArray N (outputBits N B)) := by
  let H := outputBits N B
  have he : 64*(N:ℝ)*2^B ≤ 2^H := by
    have hu : (N:ℝ) ≤ 2^precision N := by exact_mod_cast precisionBound N
    unfold H outputBits
    rw [pow_add,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (2:ℝ)^B)]
  have hp := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=B))
    (Nat.cast_nonneg (α:=ℝ) N)
  have ht := (abs_le.mp (totalBound hn H)).1
  change _ ≤ (total N.sqrt (traceArray N H):ℝ)
  linarith only [ht,he,divisorLower hn H,hp,Nat.cast_nonneg (α:=ℝ) N]

theorem quotientError (hn : 2 ≤ N) (B : ℕ) (hi : i < N.sqrt) :
    let v := traceArray N (outputBits N B)
    let d := total N.sqrt v
    |(↑(v.getD i 0 * (2:ℤ)^B):ℝ)/d - 2^B * weights N i| ≤ 1/2 := by
  intro v d
  let H := outputBits N B
  let a := v.getD i 0
  let w := weights N i
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd : 16*(N:ℝ)*2^B ≤ d := largeTotal hn B
  have hd' : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd
  obtain ⟨hl,hu⟩ := actualWeights N (by omega)
  have hw : w ≤ 1 :=
    (single_le_sum (f:=weights N) (fun j _ => hl j) (mem_range.mpr hi)).trans_eq hu
  have ha : |(a:ℝ)-divisor N H*w| ≤ 4*N.sqrt := diagBound hn H hi
  have hb : |((d:ℝ)-divisor N H)*w| ≤ 4*N := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ w from hl i)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans (totalBound hn H)
  have h : |(a:ℝ)-d*w| ≤ 8*N := by
    rw [show (a:ℝ)-d*w = (a-divisor N H*w) - (d-divisor N H)*w by ring]
    have hk : (N.sqrt:ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le_self N
    exact (abs_sub _ _).trans ((add_le_add ha hb).trans (by linarith))
  change |(↑(a*(2:ℤ)^B):ℝ)/d - 2^B*w| ≤ _
  push_cast
  rw [div_sub' hd'.ne',abs_div,abs_of_pos hd',div_le_iff₀ hd',
    show (a:ℝ)*2^B-d*(2^B*w) = (a-d*w)*2^B by ring,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^B)]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (by linarith)

theorem weightAccurate (hn : 2 ≤ N) (B : ℕ) (hi : i < N.sqrt) :
    |(↑((build N B).getD i 0):ℝ)/2^B - weights N i| ≤ stepSize B := by
  let v := traceArray N (outputBits N B)
  let d := total N.sqrt v
  let x := (↑(v.getD i 0 * (2:ℤ)^B):ℝ)/d
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd : (0:ℝ) < d := lt_of_lt_of_le (by positivity) (largeTotal hn B)
  have ha : (build N B).getD i 0 = round x := by
    have he : (build N B).getD i 0 = nearest (v.getD i 0 * (2:ℤ)^B) d := by
      simp [build,v,d,Array.getD_eq_getD_getElem?,hi]
    rw [he,nearestEq _ _ (by exact_mod_cast hd)]
  have hp : (0:ℝ) < 2^B := by positivity
  rw [ha,div_sub' hp.ne',abs_div,abs_of_pos hp,stepSize,← one_div,div_le_div_iff_of_pos_right hp]
  exact (abs_sub_le _ x _).trans ((add_le_add ((abs_sub_comm _ _).trans_le (abs_sub_round x))
    (quotientError hn B hi)).trans_eq (by norm_num))

end
end Rectangles.Analysis.WindowDigits
