import FastLedgerBinsSigned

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
namespace Bins
open Strand Ledger.Group
variable {d' e' r l : ℕ} {u v : ℕ → ℤ}
variable {addr : α → ℕ → ℕ} {f : α → ℕ → ℤ}

structure Inputs (W : World α) (p n : α → ℕ) (addr : α → ℕ → ℕ) (f : α → ℕ → ℤ) : Prop where
  size : Num W.env p
  count : Num W.env n
  valid : ∀ x, ∀ i < n x, addr x i < p x
  step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    Num U.env i → (∀ y, i y < n (q y)) → Num U.env (fun y ↦ addr (q y) (i y)) ∧
      Z U.env (fun y ↦ f (q y) (i y))

theorem totalBound {g : ℕ → ℤ} (a : ℕ → ℕ) (hg : ∀ j < i, (g j).natAbs ≤ r) (j : ℕ) :
    (value a g i j).natAbs ≤ i*r := by
  have he : |value a g i j| ≤ ∑ _ ∈ range i, (r:ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro k hk
    have hu := hg k (mem_range.mp hk)
    split
    · simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hu)
    · simp
  rw [sum_const,card_range,nsmul_eq_mul] at he
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs,Nat.cast_mul] using he)

namespace Inputs
variable (h : Inputs W p n addr f)
include h

theorem limit : ∃ c, ∀ x, 2^32 ≤ W.N x → ∀ i < n x, (f x i).natAbs ≤ 2^(c*precision (W.N x)) := by
  let I := {p : α × ℕ // p.2 < n p.1}
  let q : I → α := fun y ↦ y.val.1
  let i : I → ℕ := fun y ↦ y.val.2
  have hi : ∀ y, i y < n (q y) := fun y ↦ y.property
  have hg := h.step (Estimate.over W q i) (Estimate.index h.count hi) hi
  obtain ⟨c,hc⟩ := Estimate.size hg.2.natAbs
  exact ⟨c,fun x hx j hj ↦ hc ⟨(x,j),hj⟩ hx⟩

theorem compact : ∃ c, ∀ x, 2^32 ≤ W.N x → ∀ i ≤ n x,
    Enclosed (2^(c*precision (W.N x))) (code.pack (state (p x) (addr x) (f x) i)) := by
  obtain ⟨a,ha⟩ := Estimate.size h.size
  obtain ⟨b,hb⟩ := Estimate.size h.count
  obtain ⟨d,hd⟩ := h.limit
  have he := (BSize.Linear.bit.mul b).power.mul (BSize.Linear.bit.mul d).power
  obtain ⟨c,hc⟩ := BSize.cost (BSize.Linear.bit.mul a).power he
  refine ⟨c,fun x hx i hi ↦ Enclosed.up ?_ (hc _ hx)⟩
  apply Enclosed.tab (d:=Codec.signed)
    (f:=fun j : Fin (p x) ↦ value (addr x) (f x) i j.val) _ (ha x hx)
  intro j
  refine Enclosed.single (z:=value (addr x) (f x) i j.val) ?_ ?_
  · exact (totalBound (addr x) (fun k hk ↦ hd x hx k (hk.trans_le hi)) j.val).trans
      (Nat.mul_le_mul_right _ (hi.trans (hb x hx)))
  · exact Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))

end Inputs
end Bins
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
