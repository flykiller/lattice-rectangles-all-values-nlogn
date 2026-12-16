import FastLedgerSheetsSlot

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

def mass (d e : ℕ) := if 1 < e ∧ e ∣ d then e.totient else 0

theorem massBound (d : ℕ) : ∑ e ∈ range (d+1), mass d e ≤ d := by
  simp only [mass,← sum_filter]
  refine (sum_le_sum_of_subset ?_).trans_eq (Nat.sum_totient d)
  intro e he
  obtain ⟨hl,hu,hv⟩ := mem_filter.mp he
  have := mem_range.mp hl
  exact Nat.mem_divisors.mpr ⟨hv,by omega⟩

theorem bankCost (N d : ℕ) :
    amount (d+1) (cost N d) ≤ 24028*(d*precision N)+7*(d+1)+1 := by
  have h : ∑ e ∈ range (d+1), cost N d e ≤
      ∑ e ∈ range (d+1), (24028*(mass d e*precision N)+4) := by
    refine sum_le_sum ?_
    intro e _
    unfold cost mass active
    split <;> simp only [mul_zero,zero_mul,mul_one] <;> omega
  rw [sum_add_distrib,← mul_sum,← sum_mul,sum_const,card_range,smul_eq_mul] at h
  rw [amountEq]
  have := Nat.mul_le_mul_right (precision N) (massBound d)
  omega

def bank (ord wt : Bool) (N d : ℕ) := Array.ofFn fun e : Fin (d+1) ↦ slot ord wt N d e.val
def bankCode := slotCode.array #[]
theorem measureBank : Measured bankCode := Measured.array measureSlot _

def lineWidth (d : ℕ) := d+1+(∑ e ∈ range (d+1), width d e)+1

theorem bankWidth (ord wt : Bool) (N d : ℕ) :
    (bankCode.pack (bank ord wt N d)).length = lineWidth d := by
  exact Ledger.tabLength slotCode (fun e : Fin (d+1) ↦ slot ord wt N d e.val) (width d)
    (fun _ ↦ length ..)

theorem lineBound (d : ℕ) : lineWidth d ≤ 2221*d+77 := by
  have h : ∑ e ∈ range (d+1), width d e ≤ ∑ e ∈ range (d+1), (2145*mass d e+75) := by
    refine sum_le_sum ?_
    intro e _
    unfold width mass active
    split <;> simp only [mul_zero,zero_mul,one_mul] <;> omega
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul] at h
  have := massBound d
  rw [lineWidth]
  omega

theorem issueBank (h : Inputs W ord wt) (hd : Num W.env D)
    (hl : ∀ x, D x < 4*(W.N x).sqrt) :
    Issued W (fun x ↦ bankCode.pack (bank ord wt (W.N x) (D x)))
      (fun x ↦ amount (D x+1) (cost (W.N x) (D x))) := by
  refine Issued.varTab (E:=slotCode) (C':=fun x ↦ cost (W.N x) (D x))
    (f:=fun x (i : Fin (D x+1)) ↦ slot ord wt (W.N x) (D x) i.val)
    measureSlot (hd.add (Num.const 1)) ?_
  intro β U q i v hi hv
  have g := issue (h.extend v) (v.number hd) hi (fun y ↦ by rw [v.size];exact hl _)
    (fun y ↦ Nat.lt_succ_iff.mp (hv y))
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at g
  exact g

end Sheets
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
