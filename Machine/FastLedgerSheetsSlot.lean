import FastLedgerSheetsRun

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

def active (d e : ℕ) := if 1 < e ∧ e ∣ d then 1 else 0

theorem member (hu : e' ≤ d') (hl : i < active d' e') : e' ∈ divisors d' := by
  unfold active at hl
  split at hl
  · rename_i h
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.2,by omega⟩,h.1⟩
  · omega

theorem pos (hl : i < active d' e') : 0 < e' := by
  unfold active at hl
  split at hl <;> omega

def slot (ord wt : Bool) (N d e : ℕ) :=
  Array.ofFn fun i : Fin (active d e) ↦ page (job N d (pos i.isLt) ord wt)

def dummy : Convolve.Job :=
  ⟨Shape.one,0,0,0,fun _ ↦ Digits.num 0,fun _ ↦ Digits.num 0⟩
def slotCode := code.array (page dummy)
def width (d e : ℕ) := active d e + active d e*(2145*e.totient+73)+1
def cost (N d e : ℕ) := (24028*(e.totient*precision N)+3)*active d e+1

theorem measureSlot : Measured slotCode := Measured.array measured _

theorem length (ord wt : Bool) (N d e : ℕ) :
    (slotCode.pack (slot ord wt N d e)).length = width d e := by
  change (code.arrayWords _).length = _
  rw [slot,Ledger.tabLength code _ (fun _ ↦ 2145*e.totient+73)
    (fun i ↦ words N d (pos i.isLt) ord wt),sum_const,card_range,smul_eq_mul]
  rfl

theorem mask (hd : Num W.env D) (he : Num W.env E) :
    Terms.Flag W (fun x ↦ 1 < E x ∧ E x ∣ D x) :=
  (Terms.Flag.lt (Num.const 1) he).both (Terms.Flag.divides he hd)

theorem issue (h : Inputs W ord wt) (hd : Num W.env D) (he : Num W.env E)
    (hl : ∀ x, D x < 4*(W.N x).sqrt) (hu : ∀ x, E x ≤ D x) :
    Issued W (fun x ↦ slotCode.pack (slot ord wt (W.N x) (D x) (E x)))
      (fun x ↦ cost (W.N x) (D x) (E x)) := by
  have hn : Num W.env (fun x ↦ active (D x) (E x)) :=
    Num.select (mask hd he).val (Num.const 1) (Num.const 0)
  refine Issued.tabulate (E:=code)
    (f:=fun x (i : Fin (active (D x) (E x))) ↦ page (job (W.N x) (D x) (pos i.isLt) ord wt))
    (t:=fun x ↦ 24028*((E x).totient*precision (W.N x))) measured hn ?_
  intro β U q i v _ hv
  have hh : At U (fun y ↦ D (q y)) (fun y ↦ E (q y)) ord wt :=
    ⟨h.extend v,v.number hd,v.number he,
      fun y ↦ mem_Ico.mpr ⟨(pos (hv y)).trans_le (hu (q y)),by rw [v.size];exact hl _⟩,
      fun y ↦ member (hu _) (hv y)⟩
  have gr := hh.issue
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at gr
  exact gr

end Sheets
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
