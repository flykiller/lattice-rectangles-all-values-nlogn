import Saving

noncomputable section
namespace Rectangles.Analysis
open Filter
open scoped Topology

def transform (N : ℕ) (U : ℕ → ℂ) (k : ℕ) :=
  recoverAt (grid N) k (rad N) (root (grid N)) U
def activeEstimate (N k : ℕ) := mainValue N k + transform N (sparseData N) k
def activeOutput (N : ℕ) := countFrom N (activeEstimate N)
def analyticError (N : ℕ) := saving N + 2 * budget 8 N

theorem transformStability {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) (U V : ℕ → ℂ) :
    ‖transform N U k - transform N V k‖ ≤
      (rad N^N)⁻¹ * meanNorm (grid N) (fun s => U s - V s) := by
  have hm := (gridBounds N hN).1
  have hm0 : 0 < grid N := by omega
  have hz : IsPrimitiveRoot (root (grid N)) (grid N) := Complex.isPrimitiveRoot_exp _ hm0.ne'
  obtain ⟨hl,hu⟩ : 0 < rad N ∧ rad N < 1 := radiusUnit _ _ hm0
  exact stable hz hm0 hk hl hu.le U V

theorem activeBound {N k : ℕ} (hN : 2^256 ≤ N) (hk : k ≤ N) :
    ‖activeEstimate N k - target k‖ ≤ analyticError N := by
  have hn : 2 ≤ N := by omega
  refine (norm_sub_le_norm_sub_add_norm_sub _ (estimate N k) _).trans
    (add_le_add ?_ (packedBound hn hk))
  rw [activeEstimate,estimate,add_sub_add_left_eq_sub]
  exact (transformStability hn hk _ (data N)).trans (omissionBound hN)

theorem analyticLimit : Tendsto analyticError atTop (𝓝 0) := by
  simpa only [mul_zero,add_zero] using!
    savingLimit.add ((budgetLimit 8).const_mul 2)

theorem uniformRecovery :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k ≤ N, ‖activeEstimate N k - target k‖ < 1/4 := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp analyticLimit
    (1/4) (by norm_num))
  refine ⟨max (2^256) A,?_⟩
  intro N hN k hk
  have ht := hA N (by omega)
  rw [Real.dist_eq,sub_zero] at ht
  exact lt_of_le_of_lt (activeBound (by omega) hk) (lt_of_le_of_lt (le_abs_self _) ht)

/-- S contains the two approximate rational coefficients. U contains
    approximate packed samples on the active arcs. Z is the result after
    the numerical transform and addition of the two parts. -/
def numericalError (N : ℕ) (S U Z : ℕ → ℂ) (k : ℕ) :=
  ‖Z k - (S k + transform N U k)‖ + ‖S k - mainValue N k‖ +
    (rad N^N)⁻¹ * meanNorm (grid N) (fun s => U s - sparseData N s)

theorem numericalBound {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) (S U Z : ℕ → ℂ) :
    ‖Z k - activeEstimate N k‖ ≤ numericalError N S U Z k := by
  unfold numericalError
  rw [add_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (S k + transform N U k) _).trans
    (add_le_add le_rfl ?_)
  rw [activeEstimate,add_sub_add_comm]
  exact norm_add_le_of_le le_rfl (transformStability hN hk U _)

theorem activeCertificate {N : ℕ} (hN : 2^256 ≤ N) (S U Z : ℕ → ℂ)
    (test : ∀ k, 0 < k → k ≤ N → numericalError N S U Z k + analyticError N < 1/2)
    (n : ℕ) (hn : n ≤ N) : countFrom N Z n = formula N n := by
  apply countCorrect _ _ n hn
  intro k hk hkN
  exact lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ (activeEstimate N k) _).trans
    (add_le_add (numericalBound (by omega) hkN S U Z) (activeBound hN hkN))) (test k hk hkN)

theorem robustRecovery :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S U Z : ℕ → ℂ,
      (∀ k, 0 < k → k ≤ N → numericalError N S U Z k ≤ 1/4) →
        ∀ n ≤ N, countFrom N Z n = formula N n := by
  obtain ⟨A,hA⟩ := uniformRecovery
  refine ⟨max 2 A,?_⟩
  intro N hN S U Z ht n hn
  apply countCorrect _ _ n hn
  intro k hk hkN
  refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (activeEstimate N k) _) ?_
  have h1 := (numericalBound (by omega) hkN S U Z).trans (ht k hk hkN)
  have h2 := hA N (by omega) k hkN
  linarith only [h1,h2]

/-- Equations (7) and (8) evaluated only on the active pairs, one complex
    transform, rounding, the prime sieve and the five running moments. -/
theorem activeCorrect :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n ≤ N, activeOutput N n = formula N n := by
  obtain ⟨A,hA⟩ := uniformRecovery
  refine ⟨A,?_⟩
  intro N hN n hn
  apply countCorrect _ _ n hn
  intro k _ hk
  exact (hA N hN k hk).trans (by norm_num)

def hybrid (cut N : ℕ) :=
  if cut ≤ N then activeOutput N
  else output N 1 (exactS (fun _ => 1)) (exactE (Nat.sqrt N) 1 (fun _ => 1))

theorem allSizes :
    ∃ cut : ℕ, ∀ N n : ℕ, n ≤ N → hybrid cut N n = formula N n := by
  obtain ⟨cut,h⟩ := activeCorrect
  refine ⟨cut,?_⟩
  intro N n hn
  unfold hybrid
  split
  · exact h N (by assumption) n hn
  · exact exactOutput N _ (Nat.lt_succ_sqrt N) 1 (by decide)
      (fun _ => 1) (fun _ _ => rfl) n hn

#print axioms activeCertificate
#print axioms robustRecovery
#print axioms activeCorrect
#print axioms allSizes
end Rectangles.Analysis
