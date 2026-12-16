import SampleRow
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N t k m b : ℕ} {u : ℝ}

def closeTo (N t k : ℕ) (u : ℝ) :=
  ∀ b ≤ N.sqrt, |centerB N t b (uniformPlan N k).J - turns N u b| ≤ (uniformPlan N k).H/16

theorem nodeClose (hn : 2 ≤ N) (hk : 0 < k) (hm : 0 < m) (hdiv : k ∣ m)
    (t : ℕ) (j : Fin 94) : closeTo N t k (nodeAngle N t m j) := by
  intro b hb
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hj : 0 < bins N m := by unfold bins; positivity
  have hd : 0 < bins N k := by unfold bins; positivity
  obtain ⟨hl,hu⟩ := nestedAngle hdiv hj t j
  let J := (uniformPlan N k).J
  have he : J = (bins N k:ℝ) := by simp [J,uniformPlan,bins]
  have hJ : 0 < J := by rw [he]; positivity
  have hc : ((⌊(t:ℝ)/grid N*J⌋:ℤ):ℝ) = cellNumber N t k := by
    have hv := Int.natCast_floor_eq_floor (by positivity : 0 ≤ (t:ℝ)/grid N*J)
    exact_mod_cast hv.symm
  rw [← he] at hl hu
  let x := nodeAngle N t m j
  have hx : |(cellNumber N t k:ℝ)+1/2 - x*J| ≤ 1/2 := by
    unfold x; rw [abs_le]; constructor <;> linarith
  have hh : centerB N t b J - turns N x b =
      ((cellNumber N t k:ℝ)+1/2 - x*J) * b/J := by
    rw [sharedCenter _ _ _ _ hJ,hc,turns]
    field_simp
  rw [hh,abs_div,abs_of_pos hJ,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) b)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)) hJ.le).trans ?_
  have h : (b:ℝ) ≤ growthR N*N.sqrt :=
    (show (b:ℝ) ≤ N.sqrt by exact_mod_cast hb).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  unfold J uniformPlan
  dsimp only
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) k)]
end Rectangles.Analysis.Line.Nodal
