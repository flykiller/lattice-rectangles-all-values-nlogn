import FastLedgerAxis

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
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
variable {r l e' d' : ℕ} {u : Shape}

def layout (e : ℕ) := if he : 0 < e then (Machine.Mixed.radix he).shape else Shape.one

theorem dimension (he : 0 < e') : (layout e').size = e'.totient := by
  rw [layout,dite_eq_left he,Machine.Mixed.sizeEq he]

theorem positive (he : 0 < e') : 0 < (layout e').size :=
  (dimension he).symm ▸ (Nat.totient_pos.mpr he)

theorem upper (he : 0 < e') : (layout e').size ≤ e' :=
  (dimension he).trans_le (Nat.totient_le _)

theorem block (he : e' ∈ divisors d') : 0 < e' ∧ e' ≤ d' := by
  obtain ⟨hd,h⟩ := mem_filter.mp he
  exact ⟨by omega,Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.mem_divisors.mp hd).1⟩

theorem rowCount (d : ℕ) :
    ∑ e ∈ divisors d, (layout e).size ≤ d := by
  calc
    _ = ∑ e ∈ divisors d, e.totient :=
      sum_congr rfl fun _ he => dimension (block he).1
    _ ≤ ∑ e ∈ d.divisors, e.totient :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := Nat.sum_totient _

theorem cutoff (N : ℕ) : 4*N.sqrt ≤ 2^(precision N+2) := by
  rw [pow_add]
  have := (Nat.sqrt_le_self N).trans (Signal.powerSize N)
  omega

theorem logCap (_hs : 0 < l) (hl : l ≤ 4*N.sqrt) : Nat.log 2 l ≤ precision N+2 :=
  (Nat.log_le_clog _ _).trans ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (hl.trans (cutoff N)))

theorem depthBound (hd : d' ∈ Ico 1 (4*N.sqrt)) (he : e' ∈ divisors d') :
    height (layout e') ≤ 12*precision N := by
  obtain ⟨hp,hu⟩ := block he
  have ht := depth (positive hp)
  have := logCap (positive hp) ((upper hp).trans (hu.trans (mem_Ico.mp hd).2.le))
  have := precisionPos N
  omega

theorem lengthSum (K : ℕ) : ∑ d ∈ Ico 1 (4*K), d ≤ 16*K^2 := by
  calc
    _ ≤ ∑ _d ∈ Ico 1 (4*K), 4*K := sum_le_sum (fun _ hd => (mem_Ico.mp hd).2.le)
    _ = (4*K-1)*(4*K) := by simp
    _ ≤ (4*K)*(4*K) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = _ := by ring

theorem sumBudget {f : ℕ → ℕ → ℕ} (C : ℕ)
    (h : ∀ d ∈ Ico 1 (4*N.sqrt), ∀ e ∈ divisors d, f d e ≤ C*(layout e).size) :
    (∑ d ∈ Ico 1 (4*N.sqrt), ∑ e ∈ divisors d, f d e) ≤ C*(16*N) := by
  have hu : ∑ d ∈ Ico 1 (4*N.sqrt), d ≤ 16*N :=
    (lengthSum N.sqrt).trans (Nat.mul_le_mul_left 16 (by rw [pow_two];exact Nat.sqrt_le N))
  apply le_trans _ (Nat.mul_le_mul_left C hu)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  refine (sum_le_sum (h d hd)).trans ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (rowCount _ )
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
