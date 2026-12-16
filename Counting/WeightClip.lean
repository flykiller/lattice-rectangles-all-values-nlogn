import WeightNormalize
import SeedCost

namespace Rectangles.Analysis.WindowDigits
open Finset Seeds
set_option maxHeartbeats 850000

def clipped (N B : ℕ) :=
  let v := build N B
  Array.ofFn fun i : Fin N.sqrt => max 0 (min ((2:ℤ)^B) (v.getD i.val 0))

def jobs (N B : ℕ) :=
  setupJobs (outputBits N B) 1 + 4*N.sqrt*(N.sqrt-1+1) + 4*N.sqrt

theorem jobsBound {N B : ℕ} (hn : 2 ≤ N) (hb : B ≤ 17*precision N+198) :
    jobs N B ≤ 1940*N := by
  have hh := setupBound (outputBits N B) (by decide : 1 ≤ 2)
  have hk : 1 ≤ N.sqrt := Nat.sqrt_pos.mpr (by omega)
  have hp := precisionSmall hn
  have hs := Nat.sqrt_le N
  have hl := Nat.sqrt_le_self N
  unfold jobs
  rw [Nat.sub_add_cancel hk,mul_assoc]
  unfold outputBits at hh ⊢
  omega

theorem clipEq {N i : ℕ} (B : ℕ) (hi : i < N.sqrt) :
    (clipped N B).getD i 0 = max 0 (min ((2:ℤ)^B) ((build N B).getD i 0)) := by
  simp [clipped,Array.getD_eq_getD_getElem?,hi]

theorem clipBound {N i : ℕ} (B : ℕ) (hi : i < N.sqrt) :
    (clipped N B).getD i 0 ∈ Icc (0:ℤ) (2^B) := by
  rw [clipEq B hi]
  exact mem_Icc.mpr ⟨le_max_left _ _,max_le (by positivity) (min_le_left _ _)⟩

theorem clipAccurate {N i : ℕ} (hn : 2 ≤ N) (B : ℕ) (hi : i < N.sqrt) :
    |(↑((clipped N B).getD i 0):ℝ)/2^B - weights N i| ≤ stepSize B := by
  obtain ⟨h0,h1⟩ := actualWeights N (by omega)
  have hw : weights N i ≤ 1 :=
    (single_le_sum (f:=weights N) (fun j _ => h0 j) (mem_range.mpr hi)).trans_eq h1
  have h := weightAccurate hn B hi
  have hp : (0:ℝ) < 2^B := by positivity
  rw [clipEq B hi]
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le] at h ⊢
  push_cast
  have hs : 0 ≤ stepSize B := by unfold stepSize; positivity
  have hh := mul_nonneg hs hp.le
  constructor
  · rw [le_sub_iff_add_le]
    exact le_max_of_le_right (le_min (by nlinarith) (by linarith))
  · rw [sub_le_iff_le_add]
    exact max_le (by nlinarith [mul_nonneg hp.le (h0 i)]) (min_le_of_right_le (by linarith))

end Rectangles.Analysis.WindowDigits
