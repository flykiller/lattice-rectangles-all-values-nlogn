import FastLedgerCombineFold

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

theorem radixNum (h : Info W b) (hp : Num W.env p) (hl : ∀ x, p x < b x)
    (ht : Num W.env t) (he : ∀ x, t x < arity (p x)) :
    Num W.env (fun x ↦ radixAt (p x) ((CRT.bases (p x))[t x]'(he x))) :=
  (h.modulus hp hl ht he).sub ((h.modulus hp hl ht he).div (h.base hp hl ht he))

theorem digitNum (h : Powers.Data W b) (hp : Num W.env p) (hl : ∀ x, p x < b x)
    (hi : Num W.env n) (ht : Num W.env t) (he : ∀ x, t x < arity (p x)) :
    Num W.env (fun x ↦ digit (p x) (n x) ((CRT.bases (p x))[t x]'(he x))) := by
  have hw := h.modulus hp hl ht he
  have hs : ∀ x, n x % CRT.power (p x) ((CRT.bases (p x))[t x]'(he x)) <
      primary (after (p x) (t x)) := by
    intro x
    rw [powerAt (he x),Factors.factor (k:=p x) ⟨t x,he x⟩]
    exact Nat.mod_lt _ (pow_pos (leastPrime _).pos _)
  exact (h.position (h.path hp hl ht he) (fun x ↦ (afterLe ..).trans_lt (hl x))
    (hi.mod hw) hs).eq (fun x ↦ Powers.posFactor (he x) _)

theorem mixing (ha : Num W.env p) (hb : Num W.env b) (hu : Num W.env n) (hv : Num W.env t) :
    Num W.env (fun x ↦ mix (p x) (b x) (n x) (t x)) :=
  Num.select (Codec.testLt hu ha)
    (Num.select (Codec.testLt hv hb) (hv.add (hb.mul hu)) (ha.mul hb)) (ha.mul hb)

theorem cellNum (h : Powers.Data W b) (hp : Num W.env p) (hl : ∀ x, p x < b x)
    (hi : Num W.env n) (ht : Num W.env t) (he : ∀ x, t x < arity (p x))
    (ha : Num W.env a') :
    Num W.env (fun x ↦ cell (p x) (n x) ((CRT.bases (p x))[t x]'(he x)) (a' x)) := by
  have hu := radixNum h.toInfo hp hl ht he
  have hd := hp.add (Num.const 2)
  have hz := ha.div hd
  exact (hd.mul (hu.mul hz)).add (mixing hu hz (digitNum h hp hl hi ht he) (ha.mod hd))

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
