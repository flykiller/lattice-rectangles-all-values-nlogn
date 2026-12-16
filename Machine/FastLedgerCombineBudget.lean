import FastLedgerCombineDirectory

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

theorem volume (l : ℕ) : (archive.pack l).length ≤ 6*l^2+12*l+1 := by
  let f := fun k ↦ 2*k+4*count k+11
  change (entryCode.arrayWords (Array.ofFn fun i : Fin l ↦ entry i.val)).length ≤ _
  rw [tabLength entryCode _ f (fun _ ↦ lengthEntry _)]
  have he : ∑ k ∈ range l, f k ≤ ∑ _k ∈ range l, (6*l+11) := by
    refine sum_le_sum ?_
    intro k hk
    have hu : count k ≤ l := (limit _).trans (mem_range.mp hk)
    have hv := mem_range.mp hk
    unfold f;omega
  rw [sum_const,card_range,smul_eq_mul] at he
  nlinarith only [he]

theorem totalTime {P : ℕ} (h : Nat.clog 2 l ≤ P) :
    amount l (cost P) ≤ (5*P+16)*l^2+19*l+1 := by
  have he : ∑ k ∈ range l, cost P k ≤ ∑ _k ∈ range l, ((5*P+16)*l+16) := by
    refine sum_le_sum ?_
    intro k hk
    have hu : count k ≤ l := (limit _).trans (mem_range.mp hk)
    have hv := mem_range.mp hk
    have ha := (arityLe hv).trans h
    have hc := Nat.le_mul_of_pos_right P (Nat.zero_lt_of_lt hv)
    unfold cost accessCost time reverseCost Patch.cost Patch.fee
    nlinarith only [ha,hc,hu,hv,Nat.mul_le_mul ha hv.le,Nat.mul_le_mul_left P hu]
  rw [sum_const,card_range,smul_eq_mul] at he
  rw [amountEq]
  nlinarith only [he]

def entries := archive.via Factors.span
def prepared := Powers.prepared.both entries

theorem space : Tapes.LinearSpace entries := by
  refine ⟨163,?_⟩
  intro N hn
  obtain ⟨_,hu,hs,_⟩ := limits hn
  exact (volume (Factors.span N)).trans (by nlinarith only [hn,hu,hs])

theorem timeBound (hn : 2^32 ≤ N) :
    amount (Factors.span N) (cost (precision N)) ≤ 545*(N*precision N) := by
  obtain ⟨_,hu,hs,_,ha⟩ := limits hn
  refine (totalTime ha).trans ?_
  have hp := Nat.le_mul_of_pos_right N (precisionPos N)
  nlinarith only [hn,hu,hs,hp,Nat.mul_le_mul_left (precision N) hs]

theorem issue (h : Cook.Inputs W) (a : Tapes.Present W Powers.prepared) : Issued.Total W entries :=
  Issued.total (generate (Powers.loaded h a)) 545 (fun _ hx ↦ timeBound hx)

theorem recipe : Arena.Recipe Combine.prepared :=
  Issued.chain Powers.recipe (Measured.via measureArchive _) space issue

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
