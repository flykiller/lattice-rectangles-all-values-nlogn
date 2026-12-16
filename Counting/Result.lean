import Growth
import Parameters

noncomputable section
namespace Rectangles.Analysis
open Real Window Finset

def order (N : ℕ) := Nat.sqrt N - 1
def weights (N : ℕ) := weight (sin (15/16 * angle N)) (order N)

theorem orderEq (N : ℕ) (hN : 0 < N) : order N + 1 = Nat.sqrt N :=
  Nat.sub_add_cancel (Nat.sqrt_pos.mpr hN)

theorem actualWeights (N : ℕ) (hN : 0 < N) :
    (∀ i, 0 ≤ weights N i) ∧ ∑ i ∈ range (Nat.sqrt N), weights N i = 1 := by
  have hk : 0 < (Nat.sqrt N : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hN
  have hu : (widthNum N : ℝ) ≤ 16 * (Nat.sqrt N : ℝ) := by
    exact_mod_cast (show widthNum N ≤ 16 * Nat.sqrt N from min_le_left _ _)
  have hlo : 0 ≤ angle N := by unfold angle; positivity
  have hhi : angle N ≤ π/2 := by
    unfold angle
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hu pi_pos.le]
  have hs : 0 ≤ sin (15/16 * angle N) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  refine ⟨nonnegative hs _,?_⟩
  have h := normalized hs (order N)
  rw [orderEq N hN] at h
  exact h

/-- Equation (12) in centred phase coordinates. No separate asymptotic
    assumptions on the arc width are needed for N at least 2^256. -/
theorem equation12 (N : ℕ) (hN : 2^256 ≤ N) (c : ℂ)
    (inactive : angle N ≤ |c.re|) (centered : |c.re| ≤ π/2) (upper : 0 ≤ c.im) :
    ‖D (order N) (angle N) (phase c ^ 2)‖ ≤
      4 * exp 7 * Nat.sqrt N * (N : ℝ)^(-alpha (ratio N)) ∧
    ‖phase c ^ 2 * deriv (D (order N) (angle N)) (phase c ^ 2)‖ ≤
      2 * exp 7 * (Nat.sqrt N : ℝ)^2 * (N : ℝ)^(-alpha (ratio N)) := by
  obtain ⟨h0,h1,h2,h3⟩ := angularParams N hN
  have he : (order N : ℝ)+1 = (Nat.sqrt N : ℝ) := by
    exact_mod_cast orderEq N (by omega)
  rw [← he] at h2 h3
  have ha : Arc (order N) (angle N) c := ⟨h0,h1,h2,inactive,centered,upper⟩
  have h := omitted ha N (precision N) (ratio N) (by omega) (precisionBound N)
    (ratioBounds N (by omega)).1 h3
  rw [he] at h
  exact h

theorem actualGrowth (N : ℕ) (hN : 0 < N) (w : Bool) :
    growth 8 (correctionCoeff (Nat.sqrt N) (weights N) w) :=
  correctionGrowth (actualWeights N hN).1 (actualWeights N hN).2 w

theorem actualAliasing (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n ≤ N, ∀ w : Bool,
      ‖leakage (correctionCoeff (Nat.sqrt N) (weights N) w)
        (grid N) n (radius (grid N) (precision N))‖ < ε := by
  obtain ⟨A,hA⟩ := uniformAliasing 8 (by norm_num) ε hε
  refine ⟨max 1 A,?_⟩
  intro N hN n hn w
  exact hA N (by omega) n hn _ (actualGrowth N (by omega) w)

/-- The data error test suffices for the actual grid. The growth estimate
    is proved for both coefficient sequences and every positive N. -/
theorem gridCertified {N n : ℕ} (hN : 2 ≤ N) (hn : n ≤ N)
    (d : ℤ) (hd : 0 < d) (s e : Estimates) (U : Bool → ℕ → ℂ)
    (check : ∀ w i, 0 < i → i ≤ N →
      let r := radius (grid N) (precision N)
      let ζ := root (grid N)
      ‖(s w i : ℂ)/d - rationalCoeff (Nat.sqrt N) (weights N) w i‖ +
      ‖(e w i : ℂ)/d - recoverAt (grid N) i r ζ (U w)‖ +
      ((r^N)⁻¹ * meanNorm (grid N) (fun j => U w j -
        sample (correctionCoeff (Nat.sqrt N) (weights N) w) r ζ j)
        + budget 8 N) < 1/2) :
    output N d s e n = formula N n := by
  obtain ⟨hl,hu,_⟩ := gridBounds N hN
  exact certifiedOutput hN hn hl hu (Nat.lt_succ_sqrt N) (weights N)
    (actualWeights N (by omega)).2 8 (by norm_num) (actualGrowth N (by omega)) d hd s e U check

#print axioms actualWeights
#print axioms equation12
#print axioms actualAliasing
#print axioms gridCertified
end Rectangles.Analysis
