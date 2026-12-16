import FastLedgerFactorsReverse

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
namespace Sheets
open Strand
variable {I J D E R : α → ℕ} {a' b' d' e' r l : ℕ} {ord wt : Bool}

theorem entryAt (g : Tapes.Present W (archive ord wt)) (hd : Num W.env D)
    (hl : ∀ x, D x < 4*(W.N x).sqrt) (he : Num W.env E) (hm : ∀ x, E x ∈ divisors (D x)) :
    Packed W code (fun x ↦ page (job (W.N x) (D x) (block (hm x)).1 ord wt)) := by
  have a : Packed W bankCode (fun x ↦ bank ord wt (W.N x) (D x)) :=
    tabGet (E:=bankCode) (deflt:=#[]) (f:=fun x (i : Fin (4*(W.N x).sqrt)) ↦ bank ord wt (W.N x) i.val)
      g (fun x ↦ ⟨D x,hl x⟩) hd
  have b : Packed W slotCode (fun x ↦ slot ord wt (W.N x) (D x) (E x)) :=
    tabGet (E:=slotCode) (deflt:=#[]) (f:=fun x (i : Fin (D x+1)) ↦ slot ord wt (W.N x) (D x) i.val)
      a (fun x ↦ ⟨E x,Nat.lt_succ_iff.mpr (block (hm x)).2⟩) he
  have ht (x : α) : 0 < active (D x) (E x) := by
    obtain ⟨ha,hb⟩ := mem_filter.mp (hm x)
    rw [active,ite_eq_left (And.intro hb (Nat.mem_divisors.mp ha).1)]
    decide
  exact tabGet (E:=code) (deflt:=page dummy) (f:=fun x (i : Fin (active (D x) (E x))) ↦
    page (job (W.N x) (D x) (pos i.isLt) ord wt)) b (fun x ↦ ⟨0, ht x⟩) (Num.const 0)

structure Ready (W : World α) (ord wt : Bool) : Prop extends data : Inputs W ord wt where
  contents : Tapes.Present W (archive ord wt)

theorem Ready.extend (h : Ready W ord wt) (v : Extends U W q) : Ready U ord wt :=
  ⟨h.data.extend v,h.contents.extend v⟩

theorem ready (h : Cook.Inputs W) (g : Tapes.Present W (built ord wt)) : Ready W ord wt :=
  ⟨loaded h g.split.1.split.1 g.split.1.split.2,g.split.2⟩

end Sheets
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
