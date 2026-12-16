import PaperTarget
import FastCyclicBudget

/- Acceptance criterion for paper/main.tex res:tree, large-N branch.
   This file defines the target. It does not assert or assume it.
   Interface convention: one setup program and one reusable query program.
   All inputs/outputs are machine words. There is no supplied cache or reader. -/
namespace Rectangles.Paper.T06
open Rectangles.Analysis
noncomputable section

def offset (v p : Bool) : ℕ := (if v then 10 else 0) + (if p then 5 else 0)

-- Each complex value has two signed numerators and one positive denominator.
def value {w : ℕ} (st : State w) (i : ℕ) : ℂ :=
  let x := fun j => ((st.mem (i+j)).val : ℂ)
  ((x 0 - x 1) + Complex.I * (x 2 - x 3)) / x 4

def sum (N s l r : ℕ) (v p : Bool) : ℂ :=
  ∑ j ∈ Finset.Icc l r, Far.targetRow N s v p j

-- Multiplying through and raising to the eighth power keeps exponents integral.
def accurate {w : ℕ} (C N s l r : ℕ) (st : State w) : Prop :=
  ∀ v p : Bool, let i := offset v p
    0 < (st.mem (i+4)).val ∧
    (l > r → value st i = 0) ∧
    ‖value st i - sum N s l r v p‖ ^ 8 * (N : ℝ) ^ (if v then 19 else 23 : ℕ) ≤ (C : ℝ)

def request {w : ℕ} (st : State w) (N s l r : ℕ) : State w :=
  ⟨0,fun i => wrap w (match i.val with
    | 0 => N
    | 1 => s
    | 2 => l
    | 3 => r
    | _ => 0),st.mem⟩

-- Arbitrary order, including repeated and adaptive queries. The invariant
-- holds initially and is preserved on the actual memory returned by each run.
def service (prep ask : Program) (C N w : ℕ) : Prop :=
  ∃ (m k b : ℕ) (start : State w) (ok : (ℕ → Word w) → Prop),
    Fits prep N w m ∧ Fits ask N w m ∧ 20 ≤ m ∧ m + 9 ≤ C*(N+1) ∧
    grid N ≤ 2^w ∧
    Runs prep m (init w N) start k b ∧ k ≤ C*(N+1)*precision N ∧ ok start.mem ∧
    ∀ (st : State w), ok st.mem → ∀ s l r : ℕ,
      s < grid N → 1 ≤ l → l ≤ N.sqrt+1 → r ≤ N.sqrt →
      ∃ (last : State w) (t cost : ℕ),
        Runs ask m (request st N s l r) last t cost ∧ t ≤ C ∧
        accurate C N s l r last ∧ ok last.mem

def Goal : Prop :=
  ∃ (prep ask : Program) (a C : ℕ), 0 < a ∧ 0 < C ∧
    ∀ N : ℕ, 2^32 ≤ N → service prep ask C N (a * precision N)

end
end Rectangles.Paper.T06
