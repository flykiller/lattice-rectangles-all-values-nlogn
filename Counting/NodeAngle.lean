import NodeCount
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {t m k r : ℕ}

def nodeAngle (N t m : ℕ) (j : Fin 94) : ℝ :=
  ((cellNumber N t m:ℝ) + (Wide.numerator j:ℝ)/1048576)/bins N m

theorem nodeFrac (N t m : ℕ) (j : Fin 94) :
    nodeAngle N t m j =
    ((1048576 * cellNumber N t m + Wide.numerator j : ℕ):ℝ) /
      ((1048576 * bins N m:ℕ):ℝ) := by
  unfold nodeAngle
  push_cast
  ring
set_option maxRecDepth 8192 in

theorem angleInside (hb : 0 < bins N m) (t : ℕ) (j : Fin 94) :
    cellNumber N t m ≤ nodeAngle N t m j * bins N m ∧
    nodeAngle N t m j * bins N m ≤ cellNumber N t m + (1:ℝ) := by
  have hh : (Wide.numerator j:ℝ) ≤ 1048576 := by
    have hu : ∀ i, Wide.numerator i ≤ 1048576 := by decide
    exact_mod_cast hu j
  rw [nodeAngle,div_mul_cancel₀ _ (by positivity)]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (Wide.numerator j)]

theorem nestedAngle (hk : k ∣ m) (hb : 0 < bins N m) (t : ℕ) (j : Fin 94) :
    cellNumber N t k ≤ nodeAngle N t m j * bins N k ∧
    nodeAngle N t m j * bins N k ≤ cellNumber N t k + (1:ℝ) := by
  obtain ⟨d,hd⟩ := hk
  have he : bins N m = bins N k*d := by rw [hd,bins,bins,← mul_assoc]
  have hp : 0 < d := Nat.pos_of_mul_pos_left (he ▸ hb : 0 < bins N k*d)
  have hh : cellNumber N t k = cellNumber N t m/d := by
    rw [hd,cellNumberMul N t k d hp.ne']
  have hu : (cellNumber N t k:ℝ)*d ≤ cellNumber N t m := by
    rw [hh]; exact_mod_cast Nat.div_mul_le_self (cellNumber N t m) d
  have hv : (cellNumber N t m:ℝ)+1 ≤ ((cellNumber N t k:ℝ)+1)*d := by
    rw [hh]
    exact_mod_cast (show cellNumber N t m+1 ≤ (cellNumber N t m/d+1)*d from
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _))
  obtain ⟨ha,hc⟩ := angleInside hb t j
  rw [he,Nat.cast_mul,← mul_assoc] at ha hc
  exact ⟨le_of_mul_le_mul_right (hu.trans ha) (by positivity : 0 < (d:ℝ)),
    le_of_mul_le_mul_right (hc.trans hv) (by positivity : 0 < (d:ℝ))⟩

def rawPhase (N : ℕ) (x : ℝ) (b : ℕ) : ℂ :=
  -((b:ℝ)*depth N:ℝ) + ((x*b)*(2*π):ℝ)*Complex.I

theorem nodeTerm (hb : 0 < bins N m) (t b : ℕ) (j : Fin 94) (w : Bool) :
    Far.cell N t (uniformPlan N m).J w b (Wide.fixed j) =
    kernel w (rawPhase N (nodeAngle N t m j) b) := by
  let J := (uniformPlan N m).J
  have hj : J = (bins N m:ℝ) := by simp [J,uniformPlan,bins]
  have hp : 0 < J := by rw [hj]; positivity
  have hc : ((⌊(t:ℝ)/grid N*J⌋:ℤ):ℝ) = cellNumber N t m := by
    have hv := Int.natCast_floor_eq_floor (by positivity : 0 ≤ (t:ℝ)/grid N*J)
    exact_mod_cast hv.symm
  let q := round (centerB N t b J)
  let x := nodeAngle N t m j
  have he : offsetB N t b J + slopeB b J * ((Wide.numerator j:ℝ)/524288-1) = x*b-q := by
    change centerB N t b J - q + _ = _
    rw [sharedCenter _ _ _ _ hp,hc,slopeB]
    unfold x nodeAngle
    rw [← hj]
    field_simp; ring
  have hw : wave (offsetB N t b J) (slopeB b J) (b*depth N/2) (Wide.fixed j) =
      Complex.exp (rawPhase N x b) := by
    rw [Wide.fixed,wavePeriod _ _ _ _ 0,Int.cast_zero,sub_zero,he,Window.phase,← Complex.exp_nat_mul]
    have hz := Complex.exp_int_mul_two_pi_mul_I (-q)
    rw [← mul_one (Complex.exp (rawPhase N x b)),← hz,← Complex.exp_add]
    congr 1
    unfold rawPhase
    push_cast
    rw [add_mul _ _ Complex.I,mul_assoc _ Complex.I Complex.I,Complex.I_mul_I]
    ring
  unfold Far.cell term kernel
  rw [hw]

end Rectangles.Analysis.Line
