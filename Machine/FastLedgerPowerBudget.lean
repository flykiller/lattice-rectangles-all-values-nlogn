import FastLedgerPowerIndex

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

namespace Powers
open Factors Trial
variable {b : α → ℕ} {a' : α → ℕ}

def charts (l : ℕ) := Array.ofFn fun i : Fin l ↦ pair i.val
def empty : Array ℕ × ℕ × Array ℕ := (#[],0,#[])
def archive := (rowCode.array empty).via charts

theorem measureArchive : Measured archive := Measured.via (Measured.array Powers.measure empty) charts

theorem rowBound (hk : k < l) : sizeAt k ≤ l ∧ primary k ≤ l := by
  have hh : primary k ≤ l := (primaryBound _).trans hk
  exact ⟨(short ..).trans hh,hh⟩

theorem volume (l : ℕ) : (archive.pack l).length ≤ 4*l^2+6*l+1 := by
  let f := fun k ↦ 2*sizeAt k+2*primary k+5
  change (rowCode.arrayWords (Array.ofFn fun i : Fin l ↦ pair i.val)).length ≤ _
  rw [tabLength rowCode _ f (fun _ ↦ rowLength _)]
  have he : ∑ k ∈ range l, f k ≤ ∑ _k ∈ range l, (4*l+5) := by
    refine sum_le_sum ?_
    intro k hk
    obtain ⟨hu,hv⟩ := rowBound (mem_range.mp hk)
    unfold f;omega
  rw [sum_const,card_range,smul_eq_mul] at he
  nlinarith only [he]

theorem totalTime (l P : ℕ) :
    amount l (rowCost P) ≤ (P+10)*l^2+9*l+1 := by
  have he : ∑ k ∈ range l, rowCost P k ≤ ∑ _k ∈ range l, ((P+10)*l+6) := by
    refine sum_le_sum ?_
    intro k hk
    obtain ⟨hu,hv⟩ := rowBound (mem_range.mp hk)
    unfold rowCost Patch.cost Patch.fee
    nlinarith only [hu,hv,Nat.mul_le_mul_left P hu]
  rw [sum_const,card_range,smul_eq_mul] at he
  rw [amountEq]
  nlinarith only [he]

theorem generate (h : Primes W b) (hb : ∀ x, 2 < b x) :
    Issued W (fun x ↦ archive.pack (b x)) (fun x ↦ amount (b x) (rowCost (precision (W.N x)))) := by
  refine Issued.varTab (E:=rowCode) (f:=fun x (i : Fin (b x)) ↦ pair i.val)
    (C':=fun x ↦ rowCost (precision (W.N x))) Powers.measure h.size ?_
  intro β U q i v hi hl
  have g := writePair (h.extend v) (fun y ↦ hb (q y)) hi hl
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at g
  exact g

end Powers
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
