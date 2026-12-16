import FarCell
noncomputable section
namespace Rectangles.Analysis.Far
open Safe Real Window Finset Polynomial
open scoped Classical
variable {N s b : ℕ}

def localX (N s : ℕ) (J : ℝ) :=
  let t := (s:ℝ) / grid N * J
  2*(t - ⌊t⌋) - 1
theorem localInside (N s : ℕ) (J : ℝ) : |localX N s J| ≤ 1 := by
  let t := (s:ℝ) / grid N * J
  change |2*(t-⌊t⌋)-1| ≤ 1
  rw [abs_le]
  constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]

def slopeB (b : ℕ) (J : ℝ) := (b:ℝ)/(2*J)
def centerB (N s b : ℕ) (J : ℝ) :=
  turns N s b - slopeB b J * localX N s J
def offsetB (N s b : ℕ) (J : ℝ) :=
  centerB N s b J - round (centerB N s b J)

theorem sharedCenter (N s b : ℕ) (J : ℝ) (hj : 0 < J) :
    centerB N s b J = b * ((⌊(s:ℝ)/grid N*J⌋:ℝ)+1/2) / J := by
  unfold centerB turns slopeB localX
  have hm : (grid N:ℝ) ≠ 0 := by unfold grid; positivity
  dsimp only
  field_simp
  ring

theorem wavePeriod (q g x y : ℝ) (k : ℤ) :
    wave q g y x = phase (↑(π*(q+g*x-k)) + ↑y*Complex.I)^2 := by
  unfold wave phase arg
  push_cast
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  have h := Complex.exp_int_mul_two_pi_mul_I (-k)
  rw [← mul_one (Complex.exp _),← h,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem atSample (N s b : ℕ) (J : ℝ) :
    wave (offsetB N s b J) (slopeB b J) (b*depth N/2) (localX N s J) =
      safePoint N s ^ b := by
  rw [safePointExp,wavePeriod _ _ _ _ (round (turns N s b) - round (centerB N s b J))]
  have hh : offsetB N s b J + slopeB b J*localX N s J -
      ((round (turns N s b) - round (centerB N s b J):ℤ):ℝ) = centered N s b := by
    unfold offsetB centered centerB
    push_cast
    ring
  rw [hh]
  rfl

def source (N s : ℕ) (w : Bool) (b : ℕ) :=
  if w then moment (safePoint N s ^ b) else geom (safePoint N s ^ b)
def cell (N s : ℕ) (J : ℝ) (w : Bool) (b : ℕ) :=
  term w (offsetB N s b J) (slopeB b J) (b*depth N/2)
def farSet (N s : ℕ) (J H : ℝ) (S : Finset ℕ) :=
  S.filter (fun b => H ≤ |offsetB N s b J|)

theorem sourceEq (N s : ℕ) (J : ℝ) (w : Bool) (b : ℕ) :
    cell N s J w b (localX N s J) = source N s w b := by
  simp only [cell,source,term,atSample]

theorem meshSep {H D J : ℝ} (hj : 0 < J) (hp : 0 < H)
    (hd : 0 ≤ D) (hm : (Nat.sqrt N:ℝ)*D ≤ H*J)
    (hb : b ≤ Nat.sqrt N) (hf : H ≤ |offsetB N s b J|) :
    Sep H (offsetB N s b J) (slopeB b J) D := by
  refine ⟨hp,abs_sub_round _,hf,?_⟩
  rw [slopeB,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)/(2*J)),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right (show (b:ℝ) ≤ Nat.sqrt N by exact_mod_cast hb) hd
  linarith

def budgetCell (D H : ℝ) (w : Bool) := 2*(4/D)^94 * capF w H
def polyPart (N s : ℕ) (J : ℝ) (w : Bool) (a : ℕ → ℂ) (U : Finset ℕ) :=
  Lagrange.interpolate univ Wide.fixed (∑ b ∈ U, a b • (cell N s J w b ∘ Wide.fixed))
def block (N s : ℕ) (J H : ℝ) (w : Bool) (a : ℕ → ℂ) (S : Finset ℕ) :=
  let U := farSet N s J H S
  (polyPart N s J w a U).eval (localX N s J : ℂ) +
    ∑ b ∈ S \ U, a b * source N s w b

theorem polyEq (N s : ℕ) (J : ℝ) (w : Bool) (a : ℕ → ℂ) (U : Finset ℕ) (x : ℂ) :
    (polyPart N s J w a U).eval x =
      ∑ b ∈ U, a b * (Lagrange.interpolate univ Wide.fixed (cell N s J w b ∘ Wide.fixed)).eval x := by
  unfold polyPart
  rw [map_sum,eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,eval_smul,smul_eq_mul]

theorem blockError (N s : ℕ) (w : Bool) {H D J : ℝ} (hj : 0 < J) (hp : 0 < H)
    (hd : 2 ≤ D) (hm : (Nat.sqrt N:ℝ)*D ≤ H*J)
    (S : Finset ℕ) (hb : ∀ b ∈ S, b ≤ Nat.sqrt N)
    (a : ℕ → ℂ) (ha : ∀ b ∈ S, ‖a b‖ ≤ 1) :
    ‖block N s J H w a S - ∑ b ∈ S, a b * source N s w b‖ ≤
      (farSet N s J H S).card * budgetCell D H w := by
  let U := farSet N s J H S
  have sub : U ⊆ S := filter_subset _ _
  have split := sum_sdiff_eq_sub (f := fun b => a b * source N s w b) sub
  change ‖(polyPart N s J w a U).eval (localX N s J : ℂ) + (∑ b ∈ S \ U, a b * source N s w b) - _‖ ≤ _
  rw [polyEq,split,show ∀ x y z : ℂ, x + (y-z) - y = x-z from fun x y z => by ring]
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => budgetCell D H w) ?_).trans_eq (by simp [U]))
  intro b h
  have hh := meshSep hj hp (by linarith : 0 ≤ D) hm (hb b (sub h)) (mem_filter.mp h).2
  rw [← mul_sub,norm_mul,← sourceEq N s J w b]
  refine (mul_le_of_le_one_left (norm_nonneg _) (ha b (sub h))).trans ?_
  exact Wide.farBound hh _ w hd (by simpa [Complex.norm_real,Real.norm_eq_abs] using localInside N s J)
end Rectangles.Analysis.Far
