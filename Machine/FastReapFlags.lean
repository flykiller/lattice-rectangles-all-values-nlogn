import FastReapRows

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Reap
open Ledger Ledger.Strand Safe
open Finset Rectangles.Sieve Rectangles.FastSieve Brush
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Flags
variable {I J : α → ℕ}

def proper (N i : ℕ) := Harmonic.active N i ∧ 1 < Harmonic.left N i ∧ 1 < Harmonic.right N i
instance (N i : ℕ) : Decidable (proper N i) := by unfold proper;infer_instance
def addend (N i : ℕ) : ℤ := if proper N i then 1 else 0
def tally (N j : ℕ) := Bins.value (Harmonic.address N) (addend N) (Harmonic.budget N) j

theorem none : tally N j = 0 ↔
    ∀ i < Harmonic.budget N, Harmonic.address N i = j → ¬proper N i := by
  rw [tally,Bins.value,Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [mem_range,addend,ite_eq_right_iff,one_ne_zero,imp_false]
  · intro i _
    unfold addend
    split_ifs <;> decide

theorem prime (hj : j ≤ N) : isPrime j = true ↔ 1 < j ∧ tally N j = 0 := by
  rw [primeSpec,none]
  constructor
  · intro hp
    refine ⟨hp.1,?_⟩
    rintro i _ he ⟨ha,hg,hm⟩
    rw [Harmonic.atDest ha] at he
    have hu := hp.2 _ ⟨Harmonic.right N i,he.symm⟩ hg
    have hv := Nat.mul_lt_mul_of_pos_left hm (Harmonic.leftPos N i)
    rw [mul_one] at hv
    unfold Harmonic.dest at he
    omega
  · rintro ⟨hh,h⟩
    refine ⟨hh,?_⟩
    rintro g ⟨m,he⟩ hg
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro hz;rw [hz,mul_zero] at he;omega)
    rcases Nat.eq_or_lt_of_le hm with heq|hl
    · have hu : m = 1 := heq.symm
      rwa [hu,mul_one,eq_comm] at he
    obtain ⟨i,hi,ha,h₁,h₂⟩ := Harmonic.cover (by omega : 0 < g) hm (he ▸ hj : g*m ≤ N)
    have hu : Harmonic.address N i = j := by rw [Harmonic.atDest ha,Harmonic.dest,h₁,h₂,← he]
    exact (h i hi hu ⟨ha,h₁ ▸ hg,h₂ ▸ hl⟩).elim

end Flags
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
