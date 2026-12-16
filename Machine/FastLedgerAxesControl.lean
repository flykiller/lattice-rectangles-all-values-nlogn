import FastLedgerAxesBoard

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

namespace Task

theorem pitchLe {B : Task} (h : 0 < B.span) (dir : Bool) (_hj : j ≤ B.steps) :
    0 < (B.layer dir j).pitch ∧ (B.layer dir j).pitch ≤ B.span := by
  have he := List.prod_take_mul_prod_drop B.route j
  rw [product] at he
  have hh : 0 < (B.route.take j).prod * (B.route.drop j).prod := he.symm ▸ h
  have hl := Nat.pos_of_mul_pos_right hh
  have hr := Nat.pos_of_mul_pos_left hh
  rw [layer,playPitch,start,one_mul]
  exact ⟨hl,(Nat.le_mul_of_pos_right _ hr).trans_eq he⟩

theorem ampLe {B : Task} (h : 0 < B.span) (dir : Bool) (hj : j ≤ B.steps) :
    (B.layer dir j).amp ≤ grow B.shape B.amp := by
  have hv : (B.layer dir B.steps).amp = grow B.shape B.amp := by
    rw [terminal,(controls ..).2];rfl
  rw [← hv]
  have hs : ∀ i ≤ B.steps, j ≤ i → (B.layer dir j).amp ≤ (B.layer dir i).amp := by
    intro i hi hx
    induction i, hx using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      rw [here B dir hi]
      exact (ih (by omega)).trans (Tensor.leGrow (s:=Shape.axis B.route[i]) (tile h hi dir).width _)
  exact hs _ le_rfl hj

theorem cap (B : Task) (h : 0 < B.span) (dir : Bool) (hj : j ≤ B.steps) :
    (B.layer dir j).amp ≤ B.span*B.amp+B.span*B.span := by
  refine (ampLe h dir hj).trans ?_
  have hd := boundDelta B.shape h
  rw [pow_two] at hd
  exact Nat.add_le_add_left ((Nat.le_add_right ..).trans hd) _

end Task

def baseline (s : Shape) : Task := ⟨s,0,0,fun _ ↦ 0⟩
def atStep (s : Shape) (j : ℕ) := ((baseline s).layer false j).amp

theorem deltaLoop (h : Board W S) : Group.Counter.Loop W
    (fun x ↦ (S x).size*(S x).size+1) (fun x ↦ (S x).dims.reverse.length)
    (fun x ↦ (S x).dims.reverse.length) (fun x ↦ atStep (S x)) := by
  refine Group.Counter.fixed ((h.size.mul h.size).add (Num.const 1)) h.steps ?_
    (Num.const 0) ?_
  · intro x i hi
    have hc := (baseline (S x)).cap (h.positive x) false hi
    rw [baseline,Nat.mul_zero,zero_add] at hc
    exact Nat.lt_succ_of_le hc
  intro β U q i v hl hi hs
  refine (growth ((h.extend v).turn hi hl) hs).eq ?_
  intro y
  unfold atStep
  rw [Task.here (baseline (S (q y))) false (hl y)]
  rfl

theorem Board.writeDelta (h : Board W S) :
    Issued W (fun x ↦ Codec.unsigned.pack (delta (S x)))
      (fun x ↦ 2*(S x).dims.reverse.length+3) := by
  refine (deltaLoop h).output.eq ?_
  intro x
  change Codec.unsigned.pack (((baseline (S x)).layer false (baseline (S x)).steps).amp) = _
  rw [Task.terminal,(controls ..).2,grow]
  simp [Task.start,baseline]

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
