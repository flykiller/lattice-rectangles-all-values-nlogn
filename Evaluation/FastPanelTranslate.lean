import FastPanelCertificate

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

noncomputable section

/-- Coefficient j after changing the local origin by h. -/
def translate (d : ℕ) (a : ℕ → ℂ) (h : ℂ) (j : ℕ) : ℂ :=
  ∑ k ∈ range (d-j), ((j+k).choose j : ℂ) * a (j+k) * h^k

theorem splitEntry (i j k : ℕ) (c : ℂ) :
    ((j+k).choose j : ℂ) * entry i (j+k) c =
      (i.choose j : ℂ) * entry (i-j) k c := by
  have he : i.choose (j+k) * (j+k).choose j = i.choose j * (i-j).choose k := by
    rw [Nat.choose_mul (Nat.le_add_right j k),Nat.add_sub_cancel_left]
  simp only [entry,← mul_assoc,← Nat.cast_mul,Nat.sub_sub]
  rw [Nat.mul_comm ((j+k).choose j),he]

theorem translatedEntry (d i j : ℕ) (c h : ℂ) :
    translate d (fun k ↦ entry i k c) h j =
      (i.choose j : ℂ) * expand (i-j) (d-j) c h := by
  simp only [translate,splitEntry,expand,evaluate,Finset.mul_sum,mul_assoc]

theorem translatedAverage (d N : ℕ) (b : Bool) (c h : ℂ) (j : ℕ) :
    translate d (coeff N b c) h j =
      avg N b (fun i ↦ (i.choose j : ℂ) * expand (i-j) (d-j) c h) := by
  simp only [← translatedEntry,translate,coeff,avg,Finset.mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

end

end Rectangles.Analysis.Digits.Fast.Panel
