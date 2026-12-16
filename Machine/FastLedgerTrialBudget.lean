import FastLedgerTrialTotal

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
namespace Trial
open Factors
variable {b : α → ℕ} {a' : α → ℕ}

def charts (l : ℕ) := Array.ofFn fun i : Fin l ↦ item i.val
def course := (chart.array (#[],0)).via charts

theorem measureCourse : Measured course :=
  Measured.via (Measured.array chartMeasure (#[],0)) charts

theorem volume (l : ℕ) : (course.pack l).length ≤ 8*l^2+4*l+1 := by
  change (chart.arrayWords (Array.ofFn fun i : Fin l ↦ item i.val)).length ≤ _
  rw [tabLength chart _ size (fun _ ↦ chartLength _)]
  have he : ∑ p ∈ range l, size p ≤ ∑ p ∈ range l, (4*l+2*testsAt p+3) := by
    refine sum_le_sum ?_
    intro p hp
    have := countBound' (mem_range.mp hp)
    unfold size testsAt
    nlinarith
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_range,smul_eq_mul,
    smul_eq_mul,← Finset.mul_sum] at he
  nlinarith only [he,totalTests l]

theorem totalTime (l P : ℕ) :
    amount l (fee P) ≤ 10*l^2+(P+5)*(2*l^2)+8*l+1 := by
  have he : ∑ p ∈ range l, fee P p ≤ ∑ p ∈ range l, (10*l+(P+5)*testsAt p+5) := by
    refine sum_le_sum ?_
    intro p hp
    have := countBound' (mem_range.mp hp)
    unfold fee sumCost testCost rowCost testsAt
    nlinarith
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_range,smul_eq_mul,
    smul_eq_mul,← Finset.mul_sum] at he
  rw [amountEq]
  nlinarith only [he,Nat.mul_le_mul_left (P+5) (totalTests l)]

theorem generate (h : Info W b) :
    Issued W (fun x ↦ course.pack (b x)) (fun x ↦ amount (b x) (fee (precision (W.N x)))) := by
  refine Issued.varTab (E:=chart) (f:=fun x (i : Fin (b x)) ↦ item i.val)
    (C':=fun x ↦ fee (precision (W.N x))) chartMeasure h.size ?_
  intro β U q i v hi hl
  have g := Trial.make (h.extend v) hi hl
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at g
  exact g

theorem read (h : Packed W course b) (hp : Num W.env p) (hl : ∀ x, p x < b x) :
    Num W.env (fun x ↦ choice (p x)) := by
  have hu := tabGet (E:=chart) (deflt:=(#[],0)) (f:=fun x (i : Fin (b x)) ↦ item i.val)
    h (fun x ↦ ⟨p x,hl x⟩) hp
  exact hu.view.2

end Trial
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
