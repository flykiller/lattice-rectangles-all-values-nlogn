import FastLedgerPathInfo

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
namespace Factors

namespace Info
variable (h : Info W n)
include h

theorem leastAt (hp : Num W.env p) (hl : ∀ x, p x < n x) :
    Num W.env (fun x ↦ least (p x)) := extract (both h.unpack.1).1 hp hl

theorem power (hp : Num W.env p) (hl : ∀ x, p x < n x) :
    Num W.env (fun x ↦ primary (p x)) := primePower h.unpack.1 hp hl

theorem tail (hp : Num W.env p) (hl : ∀ x, p x < n x) :
    Num W.env (fun x ↦ rest (p x)) := quotient h.unpack.1 hp hl

theorem path (hp : Num W.env p) (hl : ∀ x, p x < n x)
    (ht : Num W.env t) (he : ∀ x, t x < arity (p x)) :
    Num W.env (fun x ↦ after (p x) (t x)) := by
  have v : Codec.unsigned.ArrayView W (fun x ↦ row (n x) (p x)) := (h.get hp hl).view.2
  have g : Num W.env (fun x ↦ (row (n x) (p x)).getD (t x) 0) := v.getD ht 0
  refine g.eq ?_
  intro x
  simp only [row,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left ((he x).trans_le (arityLe (hl x))),Option.getD_some]

theorem base (hp : Num W.env p) (hl : ∀ x, p x < n x)
    (ht : Num W.env t) (he : ∀ x, t x < arity (p x)) :
    Num W.env (fun x ↦ (CRT.bases (p x))[t x]'(he x)) := by
  refine (h.leastAt (h.path hp hl ht he) (fun x ↦ (afterLe ..).trans_lt (hl x))).eq ?_
  intro x
  exact (factor ⟨t x,he x⟩).symm

theorem modulus (hp : Num W.env p) (hl : ∀ x, p x < n x)
    (ht : Num W.env t) (he : ∀ x, t x < arity (p x)) :
    Num W.env (fun x ↦ CRT.power (p x) ((CRT.bases (p x))[t x]'(he x))) := by
  refine (h.power (h.path hp hl ht he) (fun x ↦ (afterLe ..).trans_lt (hl x))).eq ?_
  intro x
  rw [powerAt (he x),factor (k:=p x) ⟨t x,he x⟩]

end Info
end Factors
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
