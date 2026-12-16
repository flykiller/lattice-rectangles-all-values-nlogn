import FastLedgerBases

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
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

/- A variable-length loop with a natural counter and an accumulator.
    The two fields are stored in one word using the supplied radix. -/
namespace Counter
variable {r' b : α → ℕ} {S : α → ℕ → ℕ}

def encode (r i a : ℕ) := r*i+a

theorem unpack (ha : a < k) : encode k i a / k = i ∧ encode k i a % k = a := by
  rw [encode,Nat.mul_add_div (by omega : 0 < k),Nat.div_eq_of_lt ha,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt ha]
  exact ⟨rfl,rfl⟩

structure Loop (W : World α) (r b n : α → ℕ) (S : α → ℕ → ℕ) : Prop where
  radix : Num W.env r
  ceiling : Num W.env b
  range : ∀ x, n x ≤ b x
  short : ∀ x, ∀ i ≤ n x, S x i < r x
  start : Num W.env (fun x ↦ S x 0)
  test : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ},
    Extends U W q → (∀ y, i y ≤ n (q y)) → Num U.env i →
    Num U.env (fun y ↦ S (q y) (i y)) →
      Z U.env (fun y ↦ if i y < n (q y) then 1 else 0)
  advance : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ},
    Extends U W q → (∀ y, i y < n (q y)) → Num U.env i →
    Num U.env (fun y ↦ S (q y) (i y)) → Num U.env (fun y ↦ S (q y) (i y+1))

namespace Loop
variable (h : Loop W r' b n S)
include h

theorem read {i : β → ℕ} (v : Extends U W q) (hl : ∀ y, i y ≤ n (q y))
    (hv : Num U.env (fun y ↦ encode (r' (q y)) (i y) (S (q y) (i y)))) :
    Num U.env i ∧ Num U.env (fun y ↦ S (q y) (i y)) :=
  ⟨(hv.div (v.number h.radix)).eq (fun y ↦ (unpack (i:=i y) (h.short _ _ (hl y))).1),
    (hv.mod (v.number h.radix)).eq (fun y ↦ (unpack (i:=i y) (h.short _ _ (hl y))).2)⟩

theorem machine :
    OneLoop.Machine W n (fun x i ↦ (encode (r' x) i (S x i):ℤ)) := by
  obtain ⟨d,hd⟩ := (World.realize ((h.radix.mul h.ceiling).add h.radix).val).narrow
  refine ⟨(h.start.eq (by simp [encode])).val,⟨d,?_⟩,?_,?_⟩
  · intro x hx i hi
    exact smallNatLe (hd x hx) (Nat.add_le_add (Nat.mul_le_mul_left _
      (hi.trans (h.range x))) (h.short x i hi).le)
  · intro β U q i v hl hv
    have hu := h.read v hl hv
    exact h.test v hl hu.1 hu.2
  · intro β U q i v hl hv
    have hu := h.read (i:=i) v (fun y ↦ (hl y).le) hv
    exact (((v.number h.radix).mul (hu.1.add (Num.const 1))).add (h.advance v hl hu.1 hu.2)).val

end Loop
end Counter
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
