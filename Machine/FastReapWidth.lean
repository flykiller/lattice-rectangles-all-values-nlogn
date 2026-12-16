import FastReapBound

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
namespace Pass
variable {ord : Bool} {r : ℕ} {u : ℕ × ℕ} {f : Rectangles.Sieve.Table}

def column (N : ℕ) (ord : Bool) (i : ℕ) := Bins.row (N+1) (state N ord i)

theorem atZero (N : ℕ) (ord : Bool) (i : ℕ) : state N ord i 0 = 0 := by
  have hh : ∀ u ∈ path N i, 0 ≠ u.1*u.2 := by
    intro u hu
    obtain ⟨hp,hm,_⟩ := Order.tableMem.mp ((suffix N i).sublist.subset hu)
    exact (Nat.mul_pos (by have := hp.1;omega : 0 < u.1) hm).ne
  rw [state,unchanged hh,Brush.estimates,ZTransform.estimates,Coeff.atIndex (Nat.succ_pos N),
    ite_eq_left rfl]
  split <;> rfl

theorem bits (hn : 2^32 ≤ N) (ord : Bool) (i : ℕ) (hj : j < N+1) :
    |state N ord i j| ≤ (2:ℤ)^(5*precision N) := by
  rcases Nat.eq_zero_or_pos j with h|h
  · rw [h,atZero,abs_zero];positivity
  obtain ⟨ha,hb⟩ := bounded hn ord i h (Nat.le_of_lt_succ hj)
  rw [abs_of_nonneg ha,mul_comm 5,pow_mul]
  exact hb.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast precisionBound N) _)

theorem get (N : ℕ) (ord : Bool) (i : ℕ) (hj : j < N+1) :
    (column N ord i).getD j 0 = state N ord i j := by
  simp only [column,Bins.row,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hj,
    Option.getD_some]

theorem short (h : Cook.Inputs W) (ord : Bool) :
    ∃ c, ∀ x, 2^32 ≤ W.N x → ∀ i ≤ Harmonic.budget (W.N x),
      Enclosed (2^(c*precision (W.N x))) (Bins.code.pack (column (W.N x) ord i)) := by
  obtain ⟨a,ha⟩ := Estimate.size (Harmonic.sizeNum h)
  obtain ⟨c,hc⟩ := BSize.cost (BSize.Linear.bit.mul a).power (BSize.Linear.bit.mul 5).power
  refine ⟨c,fun x hx i _ ↦ Enclosed.up ?_ (hc _ hx)⟩
  apply Enclosed.tab (d:=Codec.signed)
    (f:=fun j : Fin (W.N x+1) ↦ state (W.N x) ord i j.val) _ (ha x hx)
  intro j
  refine Enclosed.single (z:=state (W.N x) ord i j.val) ?_ (Nat.one_le_pow _ _ (by decide))
  have hs := bits hx ord i j.isLt
  rw [← Int.natCast_natAbs] at hs
  exact_mod_cast hs

end Pass
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
