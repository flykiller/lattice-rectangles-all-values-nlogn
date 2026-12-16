import FastLedgerCombineSlot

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

namespace Combine
open Factors
variable {b : α → ℕ} {a' : α → ℕ} {ps : List ℕ}

theorem axisNum (h : Info W b) (hp : Num W.env p) (hl : ∀ x, p x < b x)
    (hi : Num W.env n) (he : ∀ x, n x < (dims (p x)).length) :
    Num W.env (fun x ↦ (dims (p x))[n x]'(he x)) := by
  have hh := splitNum h hp hl
  have hz : Num W.env (fun x ↦ offset (p x)) := Num.select hh (Num.const 1) (Num.const 0)
  have ht := radixNum h hp hl (hi.sub hz) (fun x ↦ slot (he x))
  have one (i : ℕ) : (i:ℤ)=1 ↔ i=1 := by omega
  have he₀ : Z W.env (fun x ↦ if n x=0 then 1 else 0) :=
    (hi.val.equal (Z.const 0)).eq (by simp only [Int.natCast_eq_zero,implies_true])
  have he₁ : Z W.env (fun x ↦ if n x=1 then 1 else 0) :=
    (hi.val.equal (Z.const 1)).eq (by simp only [one,implies_true])
  exact (Num.select hh (Num.select he₀ (Num.const 2) (Num.select he₁
    ((h.power hp hl).div (Num.const 4)) ht)) ht).eq (fun x ↦ (dimensionAt (he x)).symm)

theorem axesNum (h : Info W b) (hp : Num W.env p) (hl : ∀ x, p x < b x)
    (hk : ∀ x, 0 < p x) :
    Num W.env (fun x ↦ (Mixed.radix (hk x)).shape.dims.length) :=
  (numAxes h hp hl).eq (fun x ↦ by rw [shape];rfl)

theorem atAxis (h : Info W b) (hp : Num W.env p) (hl : ∀ x, p x < b x)
    (hk : ∀ x, 0 < p x) (hi : Num W.env n)
    (he : ∀ x, n x < (Mixed.radix (hk x)).shape.dims.length) :
    Num W.env (fun x ↦ (Mixed.radix (hk x)).shape.dims[n x]'(he x)) := by
  have hv : ∀ x, n x < (dims (p x)).length := by
    intro x;rw [dims,← shape (hk x)];exact he x
  exact (axisNum h hp hl hi hv).eq (fun x ↦ by simp only [shape,dims])

theorem numBound (hk : 0 < k) : (Mixed.radix hk).shape.dims.length ≤ arity k+1 := by
  rw [shape,← show dims k = axes k (CRT.bases k) from rfl,length,offset]
  split <;> omega

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
