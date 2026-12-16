import PaperGeometry
noncomputable section
namespace Rectangles.Analysis.Line.Paper

-- Indices start at zero. Put the larger factors first.
def branch (N i : ℕ) := 2^((Nat.clog 2 N.sqrt + (4-i))/5)
def width (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => width N i * branch N i

variable {N i : ℕ}

theorem branchRange (N i : ℕ) :
    branch N i ≤ radius N ∧ radius N ≤ 2*branch N i := by
  unfold radius branch
  rw [mul_comm 2,← pow_succ]
  constructor <;> apply pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) <;> omega

theorem fullWidth (N : ℕ) : width N 5 = sidePow N := by
  simp only [width,branch,one_mul,← pow_add,sidePow]
  congr 1
  omega

theorem widthDiv (N : ℕ) {i j : ℕ} (h : i ≤ j) : width N i ∣ width N j := by
  induction j,h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => rw [width]; exact dvd_mul_of_dvd_left ih _

theorem widthPos (N i : ℕ) : 0 < width N i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih => rw [width]; unfold branch; positivity

theorem widthFloor (N : ℕ) (hi : 2 ≤ i) : radius N^2 ≤ 2*width N i := by
  have hh := Nat.le_of_dvd (widthPos N i) (widthDiv N hi)
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hh)
  change radius N^2 ≤ 2*(1*radius N*branch N 1)
  exact (show radius N^2 = radius N*radius N by ring).le.trans
    ((Nat.mul_le_mul_left _ (branchRange N 1).2).trans_eq (by ring))

def band (N i : ℕ) : ℝ := radius N / (2*(width N i : ℝ))

theorem levelGeometry (hn : 32769^2 ≤ N) (hi : 2 ≤ i) :
    7*band N i < 1/2 ∧ 7*band N (i+1)+1/(width N i:ℝ) ≤ band N i := by
  have hr : (16:ℝ) ≤ radius N := by exact_mod_cast (switch N).mpr hn
  refine ⟨uniqueLift hr (by exact_mod_cast widthFloor N hi),nestedBand hr ?_ ?_⟩
  · exact_mod_cast widthPos N i
  · have hh : radius N * width N i ≤ 2*width N (i+1) := by
      rw [width]
      exact (Nat.mul_le_mul_right _ (branchRange N i).2).trans_eq (by ring)
    exact_mod_cast hh

theorem levelPairs (hn : 4 ≤ N) (hi : i ≤ 5) :
    2*scheduledPairs (sidePow N) (width N i) = sidePow N ^ 2 := by
  have hs : 1 < N.sqrt := by
    by_contra! h
    have hh : N.sqrt < 2 := by omega
    rw [Nat.sqrt_lt] at hh
    omega
  have he : 2 ∣ sidePow N :=
    dvd_pow_self 2 (Nat.ne_of_gt (Nat.clog_pos (by decide : 1 < 2) hs))
  have hd : width N i ∣ sidePow N := by rw [← fullWidth]; exact widthDiv _ hi
  rw [scheduledPairs,Finset.card_product,Finset.card_range,Finset.card_range]
  generalize hs' : sidePow N = S at *
  generalize hw' : width N i = m at *
  calc
    _ = S/m*(S*m/2*2) := by ring
    _ = S/m*(S*m) := by rw [Nat.div_mul_cancel (dvd_mul_of_dvd_left he m)]
    _ = S/m*m*S := by ring
    _ = S^2 := by rw [Nat.div_mul_cancel hd,sq]

def slots37 (N : ℕ) := intervalCalls N (width N 2) (width N 3) (width N 4)

theorem scheduled37 (hn : 4 ≤ N) :
    slots37 N = 444*sidePow N^2 ∧ slots37 N ≤ 1776*N := by
  refine ⟨?_,paperCalls N _ _ _⟩
  simp only [slots37,intervalCalls]
  linarith only [levelPairs hn (by decide : 2 ≤ 5),levelPairs hn (by decide : 3 ≤ 5),
    levelPairs hn (by decide : 4 ≤ 5)]

end Rectangles.Analysis.Line.Paper
