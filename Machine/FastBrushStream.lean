import FastBrushDigits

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
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

namespace Stream
variable {A : α → Array ℤ}

theorem limited (hn : Num W.env n) (hs : ∀ x, (A x).size = n x)
    (h : ∀ x, 2^32 ≤ W.N x → ∀ i < n x, |(A x).getD i 0| ≤ (2:ℤ)^(k*precision (W.N x))) :
    Limited W (fun x ↦ Bins.code.pack (A x)) := by
  obtain ⟨b,hb⟩ := Estimate.size hn
  obtain ⟨c,hc⟩ := BSize.cost (BSize.Linear.bit.mul b).power (BSize.Linear.bit.mul k).power
  refine ⟨c,fun x hx ↦ Enclosed.up ?_ (hc _ hx)⟩
  apply Enclosed.arrayD (d:=Codec.signed) 0 _ ((hs x).trans_le (hb x hx))
  intro i hi
  apply Enclosed.single _ (by exact Nat.one_le_pow _ _ (by decide))
  have ht := h x hx i (hi.trans_eq (hs x))
  rw [← Int.natCast_natAbs] at ht
  exact_mod_cast ht

theorem emit (hn : Num W.env n) (hs : ∀ x, (A x).size = n x)
    (h : ∀ x, 2^32 ≤ W.N x → ∀ i < n x, |(A x).getD i 0| ≤ (2:ℤ)^(k*precision (W.N x)))
    (start : Z W.env (fun x ↦ (A x).getD 0 0))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y+1 < n (q y)) →
      Z U.env (fun y ↦ (A (q y)).getD (i y) 0) →
      Z U.env (fun y ↦ (A (q y)).getD (i y+1) 0)) :
    Issued W (fun x ↦ Bins.code.pack (A x)) (fun x ↦ 5*n x+1) := by
  have hw : Sequential W Codec.signed 0 A (fun _ ↦ 1) := by
    refine ⟨hn.eq (fun x ↦ (hs x).symm),(Fields.single start).writer.emit,?_⟩
    intro β U q i v hi hl g
    exact (Fields.single (step v hi (fun y ↦ (hl y).trans_eq (hs _)) g.view)).writer.emit
  refine ⟨(hw.emit FixedWidth.signed.measured).bound ?_,limited hn hs h⟩
  intro x _
  rw [hs]

theorem advance {ι : Type} {E : α → ι → ℤ} {a d z : α → ℤ}
    (ha : Z E a) (hd : Z E d) (hi : Num E n) (hz : Z E z) :
    Z E (fun x ↦ TwoPass.advance (a x) (d x) (n x) (z x)) :=
  (hz.mul (ha.sub (hi.val.mul hd))).div ((hi.add (Num.const 1)).val.mul hd)

end Stream
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
