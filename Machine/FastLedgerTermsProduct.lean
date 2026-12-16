import FastLedgerTermsCaps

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
namespace Terms
open Strand
variable {b H I J D A R : α → ℕ} {a' b' d' e' r l : ℕ}
variable {ord wt variableSide : Bool} {u v : α → Digits.Code} {P Q : α → Prop}

variable {f : α → Digits.Code} {pairs : α → Pair}

theorem runProduct (h : Cook.Inputs W) (g : Tapes.Present W Windows.archive)
    (ha : Num W.env A) (hl : ∀ x, A x < Memo.width (W.N x))
    (hu : Panel.Wire W u) (hv : Panel.Wire W v) (hb : UnitAt W b)
    (he : ∀ x, let l := ask (b x) (win (W.N x) (A x)).bound (u x).bound (v x).bound
      Memo.floorBits (W.N x) ≤ l ∧ l < Memo.floorBits (W.N x)+Memo.count (W.N x)) :
    let code := fun x ↦ Digits.mul (Digits.mul (win (W.N x) (A x)) (u x)) (v x)
    Num W.env (fun x ↦ (code x).bound) ∧ V W.env (fun x ↦ (code x).eval (b x)) := by
  have hw : Num W.env (fun x ↦ (win (W.N x) (A x)).bound) :=
    (h.root.sub (ha.sub h.root)).eq (fun x ↦ (Windows.bound ..).symm)
  have ho := UnitAt.guard (((hw.mul hu.bound).add hv.bound).add (Num.const 1))
  have hi := UnitAt.guard ((hw.add hu.bound).add (Num.const 1))
  have h₁ := hb.add ho
  have h₂ := h₁.add hi
  have hr := Windows.evaluate h g h₂.num ha hl he
  have a := (hr.mul (hu.eval _ h₂.unit)).shrink (hi.unit.add h₂.unit).val
  exact ⟨(hw.mul hu.bound).mul hv.bound,
    (a.mul (hv.eval _ h₁.unit)).shrink (ho.unit.add h₁.unit).val⟩

theorem digits (h : Cook.Inputs W)
    (hc : Num W.env (fun x ↦ count (W.N x) (D x))) :
    UnitAt W (fun x ↦ indexBits (W.N x) (D x)) :=
  (Windows.used h).add (UnitAt.guard hc)

theorem run (h : Cook.Inputs W) (g : Tapes.Present W Windows.archive)
    (hd : Num W.env D) (hc : Num W.env (fun x ↦ count (W.N x) (D x)))
    (ha : Num W.env (fun x ↦ (pairs x).1)) (hj : Num W.env (fun x ↦ (pairs x).2))
    (hp : ∀ x, pairs x ∈ Sparse.support (W.N x).sqrt (D x))
    (variableSide ord wt : Bool) :
    let code := fun x ↦ term variableSide ord wt (W.N x) (D x) (pairs x)
    Num W.env (fun x ↦ (code x).bound) ∧
    V W.env (fun x ↦ (code x).eval (indexBits (W.N x) (D x))) := by
  have hl (x : α) : (pairs x).1 < Memo.width (W.N x) := by
    have := (pairBounds (hp x)).2.2
    rw [Memo.width]
    omega
  have hu : Panel.Wire W (fun x ↦ multiplier wt (pairs x)) :=
    (Flag.fixed (wt = true)).choose (Panel.Wire.num (ha.sub hj)) (Panel.Wire.num (Num.const 1))
  exact runProduct h g ha hl hu (factorAt hd ha (ha.add hj) variableSide ord wt)
    (digits h hc) (fun x ↦ covered (h.large x) (hp x) variableSide ord wt)

end Terms
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
