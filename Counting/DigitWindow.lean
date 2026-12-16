import DigitPoint

namespace Rectangles.Analysis.Digits
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def chosen (N s j : ℕ) : Bool :=
  let v : ℤ := ↑s*↑j
  let d : ℤ := grid N
  decide (|v - nearest v d*d| * (32*(N.sqrt:ℤ)) ≤ (widthNum N:ℤ)*d)

def chosenList (N s : ℕ) :=
  ((List.range (2*N.sqrt)).filter (fun j => 1 ≤ j)).filter (chosen N s)

def dcode (N s j : ℕ) (dot : Bool) :=
  combine (List.range N.sqrt) fun i =>
    let T := N.sqrt+i
    let x := pointPower N s j
    let g := gCode N s j
    let b := if dot then add (mul (num T) g) (mCode N s j) else g
    mul (win N i) (mul (power x T) b)

noncomputable section
open scoped Classical
variable {N s j : ℕ}

theorem chosenEq (hn : 2 ≤ N) (s j : ℕ) : chosen N s j = true ↔ active N s j := by
  let v : ℤ := ↑s*↑j
  let d : ℤ := grid N
  have hd : 0 < d := by have := (gridBounds N hn).1; unfold d; omega
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hk : (0:ℝ) < N.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
  have he : centered N s j = (↑(v-nearest v d*d):ℝ)/d := by
    rw [centered,nearestEq _ _ hd,Int.cast_sub,Int.cast_mul (round _) d,sub_div,
      mul_div_cancel_right₀ _ hd'.ne']
    simp [v,d,turns]
  rw [active,he,abs_mul,abs_of_pos Real.pi_pos,abs_div,abs_of_pos hd',angle,
    mul_div_assoc Real.pi (↑(widthNum N)) (32*(N.sqrt:ℝ))]
  have cancel (x y : ℝ) : Real.pi*x ≤ Real.pi*y ↔ x ≤ y :=
    ⟨fun h => le_of_mul_le_mul_left h Real.pi_pos, fun h => mul_le_mul_of_nonneg_left h Real.pi_pos.le⟩
  rw [cancel,div_le_div_iff₀ hd' (by positivity)]
  simp only [chosen,decide_eq_true_eq]
  change |v-nearest v d*d| *(32*(N.sqrt:ℤ)) ≤ (widthNum N:ℤ)*d ↔ _
  exact_mod_cast Iff.rfl

theorem chosenSet (hn : 2 ≤ N) (s : ℕ) : (chosenList N s).toFinset =
    (indices N.sqrt).filter (active N s) := by
  ext j
  simp only [List.mem_toFinset,chosenList,List.mem_filter,List.mem_range,decide_eq_true_eq,
    chosenEq hn,mem_filter,indices,mem_Ico]
  tauto

theorem dGood (hn : 2 ≤ N) (s : ℕ) (hj : 0 < j) :
    Good (dcode N s j false) (dVal N (safePoint N s) j) ∧
    Good (dcode N s j true) (dDot N (safePoint N s) j) := by
  obtain ⟨he,hu⟩ := pointNorm hn s
  have ht := he.trans_lt hu
  have hp : ‖safePoint N s^j‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht hj.ne'
  have hx := (pointGood hn s).pow ht.le j
  obtain ⟨hg,hm⟩ := pointKernels hn s hj
  rw [dVal,dDot,averageTail _ (by omega),averageDot _ (by omega) hp]
  constructor
  · apply summed List.nodup_range (by ext; simp)
    intro i hi
    exact (goodWin hn (mem_range.mp hi)).product ((hx.pow hp.le _).product hg)
  · apply summed List.nodup_range (by ext; simp)
    intro i hi
    exact (goodWin hn (mem_range.mp hi)).product ((hx.pow hp.le _).product
      (((goodNum _).product hg).plus hm))

end
end Rectangles.Analysis.Digits
