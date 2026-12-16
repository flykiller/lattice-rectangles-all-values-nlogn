import FastPanelCell

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

def side (N t : ℕ) := 2*N.sqrt / pitch N t + 1
def cols (N t : ℕ) := 2*band N / arcPitch N t + 1
def sites (N t : ℕ) := side N t * cols N t
def row (N t j : ℕ) := j/pitch N t
def col (N t s j : ℕ) := residue N s j/arcPitch N t

theorem sidePos (N t : ℕ) : 0 < side N t := Nat.succ_pos _
theorem colsPos (N t : ℕ) : 0 < cols N t := Nat.succ_pos _

theorem inside (h : j ≤ 2*N.sqrt) (t : ℕ) : row N t j < side N t :=
  Nat.lt_succ_of_le (Nat.div_le_div_right h)

theorem insideCol (h : j ≤ 2*band N) (t : ℕ) : j / arcPitch N t < cols N t :=
  Nat.lt_succ_of_le (Nat.div_le_div_right h)

theorem indicesOK (hn : 2^32 ≤ N) (hj : j ∈ indices N.sqrt) (ha : active N s j) (t : ℕ) :
    row N t j < side N t ∧ col N t s j < cols N t :=
  ⟨inside (mem_Ico.mp hj).2.le t,insideCol (selected hn ha) t⟩

theorem sideBound (N t : ℕ) : side N t ≤ 2*pace N*2^t+1 := by
  have hp : 0 < 2^t*pace N := by unfold pace; positivity
  have h : N.sqrt < pitch N t * (2^t*pace N) := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  apply Nat.succ_le_succ
  apply le_of_mul_le_mul_right _ (pitchPos N t)
  exact (Nat.div_mul_le_self _ _).trans ((Nat.mul_le_mul_left 2 h.le).trans_eq (by ring))

theorem colsBound (N t : ℕ) : cols N t ≤ 26*spanP N*2^t+1 := by
  by_cases hk : N.sqrt = 0
  · simp [cols,band,hk]
  have hp : 0 < 13*N.sqrt*2^t := by positivity
  have h : grid N < arcPitch N t * (13*N.sqrt*2^t) :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hc : band N ≤ spanP N * (arcPitch N t * (13*2^t)) := by
    apply le_of_mul_le_mul_right _ (show 0 < N.sqrt by omega)
    exact (Nat.div_mul_le_self _ _).trans ((Nat.mul_le_mul_left (spanP N) h.le).trans_eq (by ring))
  apply Nat.succ_le_succ
  apply le_of_mul_le_mul_right _ (arcPitchPos N t)
  exact (Nat.div_mul_le_self _ _).trans ((Nat.mul_le_mul_left 2 hc).trans_eq (by ring))

theorem sitesBound (N t : ℕ) :
    sites N t ≤ (2*pace N*2^t+1)*(26*spanP N*2^t+1) :=
  Nat.mul_le_mul (sideBound N t) (colsBound N t)

end Rectangles.Analysis.Digits.Fast.Panel
