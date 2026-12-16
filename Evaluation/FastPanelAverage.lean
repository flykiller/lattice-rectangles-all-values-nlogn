import FastPanelTail

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

noncomputable section

def factor (dot : Bool) (i : ℕ) := if dot then i else 1
def avg (N : ℕ) (dot : Bool) (f : ℕ → ℂ) :=
  ∑ i ∈ range N.sqrt, (weights N i : ℂ) * (factor dot i : ℂ) * f i

def value (N : ℕ) (dot : Bool) (x : ℂ) := avg N dot (fun i ↦ x^i)
def coeff (N : ℕ) (dot : Bool) (c : ℂ) (j : ℕ) := avg N dot (fun i ↦ entry i j c)

theorem avgBound (hn : 0 < N) (b : Bool) {f g : ℕ → ℂ} {e : ℝ}
    (h : ∀ i < N.sqrt, ‖f i - g i‖ ≤ e) :
    ‖avg N b f - avg N b g‖ ≤ (factor b N.sqrt : ℝ) * e := by
  obtain ⟨hp,hs⟩ := actualWeights N hn
  unfold avg
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range N.sqrt, weights N i * ((factor b N.sqrt : ℝ) * e) := by
      refine norm_sum_le_of_le _ ?_
      intro i hi
      have hi' := mem_range.mp hi
      have hf : factor b i ≤ factor b N.sqrt := by unfold factor; split <;> omega
      rw [← mul_sub,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,
        Real.norm_of_nonneg (hp i),mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Nat.cast_le.mpr hf) (h i hi') (norm_nonneg _) (by positivity)) (hp i)
    _ = _ := by rw [← sum_mul,hs,one_mul]

theorem evaluateAvg (N d : ℕ) (b : Bool) (z : ℂ) (a : ℕ → ℕ → ℂ) :
    evaluate d (fun j ↦ avg N b (fun i ↦ a i j)) z =
      avg N b (fun i ↦ evaluate d (a i) z) := by
  simp only [evaluate,avg,sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

theorem coarseError (hn : 0 < N) (b : Bool) (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1) (d : ℕ) :
    ‖value N b x - evaluate d (coeff N b c) (x-c)‖ ≤
      (factor b N.sqrt : ℝ) * (N.sqrt * ‖x-c‖)^d := by
  unfold value coeff
  rw [evaluateAvg N d b (x-c) (fun i j ↦ entry i j c)]
  refine avgBound hn b ?_
  intro i hi
  exact (error hc hx i d).trans (by gcongr)

end

end Rectangles.Analysis.Digits.Fast.Panel
