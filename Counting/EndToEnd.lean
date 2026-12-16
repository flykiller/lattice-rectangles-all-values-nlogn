import SpreadRate
noncomputable section
namespace Rectangles.Analysis.Spread
open Finset Real Counts Geometry

variable {N n : ℕ}

theorem logEnvelope (hN : 2 ≤ N) : envelope (Nat.sqrt N) ≤ 20 * log N := by
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have h1 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (Nat.sqrt N:ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le_self N
  have hh := harmonicBound (show 0 < 4*Nat.sqrt N by omega)
  push_cast at hh
  have h3 : 2*(4*(Nat.sqrt N:ℝ)) ≤ (N:ℝ)^4 := by
    have hg := pow_le_pow_left₀ (by norm_num) h1 3
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg N),h2]
  have he := log_le_log (by positivity) h3
  rw [log_pow] at he
  norm_num at he
  have hl := log_le_log (by norm_num) h1
  unfold envelope
  linarith only [he,hh,hl,log_two_gt_d9]

theorem twoMasses (hN : 2 ≤ N) :
    mass N false + N * mass N true ≤ 4000 * (N:ℝ)^2 * log N := by
  have hp : 0 < N := by omega
  have h1 : (Nat.sqrt N:ℝ)^2 ≤ N := by rw [sq]; exact_mod_cast Nat.sqrt_le N
  refine (add_le_add (packedMass hp false) (mul_le_mul_of_nonneg_left (packedMass hp true)
    (Nat.cast_nonneg N))).trans ?_
  simp only [oneSide,Bool.false_eq_true,ite_false,ite_true]
  have hl := log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hN : (2:ℝ) ≤ N)
  have hc : (1:ℝ)/2 ≤ log N := by linarith only [hl,log_two_gt_d9]
  linarith only [sq_nonneg (N:ℝ),
    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_left hc (sq_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_left (logEnvelope hN) (sq_nonneg (N:ℝ))]

theorem exponentialMargin {x : ℝ} (hx : 5600 ≤ x) :
    40000*x^2 * exp (-(11/1000)*x) ≤ 1/16 := by
  have hp : 0 < x := by linarith
  have he : 16*40000*1000^2 ≤ exp 44 := by
    have h := expLower 44
    norm_num at h
    linarith only [h]
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num),one_mul]
  calc
    _ = 16*40000*1000^2 * (x/1000)^2 := by ring
    _ ≤ exp 44 * exp (x/1000)^2 := by
      have hh : x/1000 ≤ exp (x/1000) := by linarith only [add_one_le_exp (x/1000)]
      exact mul_le_mul he (pow_le_pow_left₀ (by positivity) hh 2) (by positivity) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_add,exp_le_exp]
      norm_num
      linarith

theorem uniformSpread (hN : provenCut ≤ N) : spreadError N ≤ 1/16 := by
  have hh := cutoffBase.trans hN
  have h2 : 2 ≤ N := by omega
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 ≤ phaseBound N := by unfold phaseBound fill; positivity
  refine (mul_le_mul (twoMasses h2) (phaseRate h2) hq (by positivity)).trans ?_
  have he : (N:ℝ)^2 * exp (-(2011/1000)*log N) = exp (-(11/1000)*log N) := by
    conv => lhs; lhs; lhs; rw [← exp_log hp]
    rw [← exp_nat_mul,← exp_add]
    congr 1
    push_cast
    ring
  refine le_trans (le_of_eq ?_) (exponentialMargin (cutoffLog hN))
  rw [← he]
  ring

/-- Two shared arrays on the uniform grid, the gcd term, the active
    correction and three quantizations of completed complex values. -/
theorem fastCounts (hN : provenCut ≤ N) (hn : n ≤ N) :
    countFrom N (roundedResult N (spreadMain N)) n = ((rectangles n).card : ℤ) :=
  spreadCounts hN (uniformSpread hN) hn

def solve (N n : ℕ) :=
  if provenCut ≤ N then countFrom N (roundedResult N (spreadMain N)) n
  else output N 1 (exactS (fun _ => 1)) (exactE (Nat.sqrt N) 1 (fun _ => 1)) n

/-- A fixed cutoff. No asymptotic or numerical hypotheses remain.
    All arithmetic within the finite sums and transformations is exact. -/
theorem solveCorrect (hn : n ≤ N) : solve N n = ((rectangles n).card : ℤ) := by
  unfold solve
  split
  · exact fastCounts (by assumption) hn
  · exact exactCount N n hn

#print axioms uniformSpread
#print axioms fastCounts
#print axioms solveCorrect
end Rectangles.Analysis.Spread
