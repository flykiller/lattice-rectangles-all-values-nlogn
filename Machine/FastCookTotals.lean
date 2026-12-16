import FastCookScan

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
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Safe WindowDigits
namespace Weights
variable {b : ℕ → ℕ} {B I J : α → ℕ} {H : ℕ}

def atTrace (N H i : ℕ) := (traceArray N H).getD i 0
def sums (b : ℕ → ℕ) (N : ℕ) := prefixes N.sqrt (atTrace N (scaleAt b N))
def totals (b : ℕ → ℕ) := scalarColumn (sums b)

theorem covered (hn : 2 ≤ N) (hk : k < N.sqrt) (H : ℕ) : |atTrace N H k| ≤ 2^(H+1) := by
  obtain ⟨hl,hu⟩ := inRange hn hk H (N.sqrt-1) 0 0
  obtain ⟨hl',hu'⟩ := inRange hn hk H (N.sqrt-1) 1 1
  unfold atTrace
  rw [trace hk,cell,pow_succ]
  dsimp only
  rw [abs_of_nonneg (add_nonneg hl hl')]
  omega

theorem totalWidth (hn : 2 ≤ N) (hi : i ≤ N.sqrt) (H : ℕ) :
    |∑ j ∈ Finset.range i, atTrace N H j| ≤ 2^(precision N+(H+1)) := by
  calc
    _ ≤ ∑ j ∈ Finset.range i, |atTrace N H j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range i, (2:ℤ)^(H+1) := Finset.sum_le_sum
      (fun _ hj ↦ covered hn ((Finset.mem_range.mp hj).trans_le hi) H)
    _ = i * (2:ℤ)^(H+1) := by simp
    _ ≤ _ := by
      rw [pow_add _ (precision N)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hi.trans ((Nat.sqrt_le_self _).trans (Signal.powerSize _))

theorem sumSize (b : ℕ → ℕ) (N : ℕ) : (sums b N).size = N.sqrt+1 := prefixSize ..

theorem sumSpace (b : ℕ → ℕ) (N : ℕ) (hn : 2^32 ≤ N) : (sums b N).size ≤ 2*N := by
  rw [sumSize]
  have := Nat.sqrt_le_self N
  omega

theorem sumsBound (hb : BSize.Linear b) : Tapes.Bound (totals b) := by
  have hw := BSize.Linear.bit.add ((scaleLinear hb).add (BSize.Linear.fixed 1))
  apply scalarBound hw (sumSpace b)
  intro N hn i hi
  rw [sumSize] at hi
  rw [sums,prefixRead _ (Nat.le_of_lt_succ hi)]
  exact totalWidth (by omega) (by omega) _

theorem makeSums (h : Params W b) (a : Tapes.Present W (whole b)) : Tapes.Makes W (totals b) := by
  apply scalarScan ((h.root.add (Num.const 1)).eq (fun x ↦ (sumSize ..).symm)) (sumSpace b)
  · exact (Z.const 0).eq (fun _ ↦ (prefixZero ..).symm)
  · intro β U q i v hi hl old
    have hu (y : β) : i y < (U.N y).sqrt := by
      have := hl y
      rw [sumSize] at this
      omega
    exact (old.add (diagonal (h.extend v) (a.extend v) hi hu)).eq
      (fun y ↦ (prefixNext _ (hu y)).symm)

theorem totalAt (h : Params W b) (a : Tapes.Present W (totals b)) :
    Z W.env (fun x ↦ WindowDigits.total (W.N x).sqrt (traceArray (W.N x) (scaleAt b (W.N x)))) := by
  apply (scalarRead a h.root).eq
  intro x
  rw [sums,prefixRead _ le_rfl,totalEq]
  rfl

end Weights
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
