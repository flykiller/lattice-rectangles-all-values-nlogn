import FastLedgerAxesTile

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
namespace Axes
open Line.ZTransform
variable {d' e' r l b H A u v z : ℕ} {dir : Bool}
open Strand
variable {S : α → Shape} {B : α → Task} {R : α → Layer} {b' : α → ℕ}

structure Board (W : World α) (S : α → Shape) : Prop where
  size : Num W.env (fun x ↦ (S x).size)
  positive : ∀ x, 0 < (S x).size
  count : Num W.env (fun x ↦ (S x).dims.length)
  axis : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    Num U.env i → (hi : ∀ y, i y < (S (q y)).dims.length) →
    Num U.env (fun y ↦ (S (q y)).dims[i y]'(hi y))

theorem board (h : Group.Combine.Data W b') (hp : Num W.env p) (hl : ∀ x, p x < b' x)
    (hk : ∀ x, 0 < p x) : Board W (fun x ↦ (Machine.Mixed.radix (hk x)).shape) := by
  refine ⟨h.units hp hl hk,?_,Group.Combine.axesNum h.toInfo hp hl hk,?_⟩
  · intro x
    rw [Machine.Mixed.sizeEq (hk x)]
    exact Nat.totient_pos.mpr (hk x)
  intro β U q i v hi hv
  exact Group.Combine.atAxis (h.toInfo.extend v) (v.number hp) (fun y ↦ hl (q y))
    (fun y ↦ hk (q y)) hi hv

theorem Board.extend (h : Board W S) (v : Extends U W q) : Board U (fun y ↦ S (q y)) :=
  ⟨v.number h.size,fun y ↦ h.positive (q y),v.number h.count,fun w ↦ h.axis (w.trans v)⟩

theorem Board.steps (h : Board W S) :
    Num W.env (fun x ↦ (S x).dims.reverse.length) :=
  h.count.eq (fun _ ↦ List.length_reverse.symm)

theorem Board.turn (h : Board W S) (hi : Num W.env n)
    (hl : ∀ x, n x < (S x).dims.reverse.length) :
    Num W.env (fun x ↦ (S x).dims.reverse[n x]'(hl x)) := by
  have he (x : α) : (S x).dims.length-1-n x < (S x).dims.length := by
    have hh := hl x
    rw [List.length_reverse] at hh
    omega
  exact (h.axis (q:=id) ⟨fun _ ↦ rfl,fun a ↦ a⟩
    ((h.count.sub (Num.const 1)).sub hi) he).eq (fun x ↦ (List.getElem_reverse (hl x)).symm)

theorem growth (hn : Num W.env n) (ha : Num W.env p) :
    Num W.env (fun x ↦ grow (.axis (n x)) (p x)) := by
  have one (i : ℕ) : (i:ℤ)=1 ↔ i=1 := by omega
  have he : Z W.env (fun x ↦ if n x=1 then 1 else 0) :=
    (hn.val.equal (Z.const 1)).eq (by simp only [one,implies_true])
  exact (hn.mul ha).add (Num.select he (Num.const 0) (Num.const 1))

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
