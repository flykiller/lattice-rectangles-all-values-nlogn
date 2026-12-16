import FastLedgerCombineBudget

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

structure Data (W : World α) (b : α → ℕ) : Prop extends Info W b where
  records : Packed W archive b

theorem loaded (h : Cook.Inputs W) (a : Tapes.Present W Combine.prepared) :
    Data W (fun x ↦ Factors.span (W.N x)) := by
  have ha := Tapes.Present.split (d:=Powers.prepared) (e:=entries) a
  exact ⟨(Powers.loaded h ha.1).toInfo,ha.2⟩

namespace Data
variable (h : Data W b)
include h

theorem extend (v : Extends U W q) : Data U (fun y ↦ b (q y)) :=
  ⟨h.toInfo.extend v,h.records.extend v⟩

theorem atEntry (hp : Num W.env p) (hl : ∀ x, p x < b x) :
    Packed W entryCode (fun x ↦ entry (p x)) :=
  tabGet (E:=entryCode) (deflt:=entry 0) (f:=fun x (i : Fin (b x)) ↦ entry i.val)
    h.records (fun x ↦ ⟨p x,hl x⟩) hp

theorem units (hp : Num W.env p) (hl : ∀ x, p x < b x) (hk : ∀ x, 0 < p x) :
    Num W.env (fun x ↦ (Mixed.radix (hk x)).shape.size) :=
  (readCount (p:=p) (h.atEntry hp hl).split.1).eq (fun x ↦ (unit (hk x) 1).1)

theorem position (hp : Num W.env p) (hl : ∀ x, p x < b x)
    (hi : Num W.env n) (he : ∀ x, n x < p x) :
    Num W.env (fun x ↦ index (p x) (n x)) :=
  readForward (p:=p) (h.atEntry hp hl).split.1 hi he

theorem fromUnit (hp : Num W.env p) (hl : ∀ x, p x < b x) (hk : ∀ x, 0 < p x)
    (u : ∀ x, Poles.U (p x)) (hu : Num W.env (fun x ↦ val (u x))) :
    Num W.env (fun x ↦ Mixed.index (Mixed.tables (hk x)) (u x)) :=
  (h.position hp hl hu (fun x ↦ valBound (hk x) _)).eq (fun x ↦ atUnit (hk x) _)

theorem toUnit (hp : Num W.env p) (hl : ∀ x, p x < b x) (hk : ∀ x, 0 < p x)
    (hi : Num W.env n) (he : ∀ x, n x < (Mixed.radix (hk x)).shape.size) :
    Num W.env (fun x ↦ val (Mixed.read (Mixed.tables (hk x)) (n x))) ∧
    Num W.env (fun x ↦ val ((Mixed.read (Mixed.tables (hk x)) (n x))⁻¹)) := by
  have hh : ∀ x, n x < count (p x) := fun x ↦ (he x).trans_eq (unit (hk x) 1).1.symm
  have g : Packed W reverseCode (fun x ↦ reverseSide (p x)) := (h.atEntry hp hl).split.2
  exact ⟨(readBackward (p:=p) g.split.1 hi hh).eq (fun x ↦ reverseEq (hk x) ⟨n x,he x⟩),
    (readDual (p:=p) g hi hh).eq (fun x ↦ dualEq (hk x) ⟨n x,he x⟩)⟩

end Data
end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
