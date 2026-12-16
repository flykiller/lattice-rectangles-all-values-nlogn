import FastLedgerAxesFrame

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

def prep (n : ℕ) := if n ≤ 1 then 0 else n
def rate (N P n : ℕ) := 214*prep n*P + 430*N*axisLoad n + 1420*N + 17
def rowCost (N : ℕ) := 1+(1+(4*N+1)+1)+1

theorem blockCost {R : Layer} (ht : Tile N R.pitch m) (H P : ℕ) :
    Temp.price (scratch N) ((block R N H m).fee P) (rowCost N) ≤ rate N P m := by
  have hw : (block R N H m).fee P ≤ 107*prep m*P+215*N*axisLoad m+1 := by
    by_cases h : m ≤ 1
    · have he : ¬ 2 < (block R N H m).cfg.length := show ¬2<m from by omega
      rw [Strand.Block.fee,Strand.Block.present,ite_eq_right he,Nat.mul_zero]
      omega
    · have h' := Strand.Block.work (block R N H m) ht.rows P
      simp only [Strand.Block.budget,block,ht.size] at h'
      rw [prep,ite_eq_right h]
      exact h'
  rw [Temp.price,scratch,rowCost,rate]
  nlinarith only [hw]

theorem Live.cycle (h : Live W n R) (hs : Num W.env n) (hb : UnitAt W b')
    (hm : Num W.env p) (ht : ∀ x, Tile (n x) (R x).pitch (p x))
    (dir : Bool) (hc : Limited W (fun x ↦ tape.pack
        (packet (n x) (Layer.step dir (b' x) (R x) (p x))))) :
    Issued W (fun x ↦ memory.pack (stored (n x) (Layer.step dir (b' x) (R x) (p x))))
      (fun x ↦ rate (n x) (precision (W.N x)) (p x)) := by
  let job := fun x ↦ block (R x) (n x) (b' x) (p x)
  let ys := fun x ↦ tape.pack (packet (n x) (Layer.step dir (b' x) (R x) (p x)))
  have g := h.ready hs hb hm ht
  have hl (x : α) : (Strand.Block.plan.pack (job x)).length ≤ scratch (n x) := by
    have hh := g.run.2.2.1 x
    simp only [block,(ht x).size] at hh
    exact hh
  have hw : Num W.env (fun x ↦ (ys x).length) :=
    (((Num.const 3).mul hs).add (Num.const 5)).eq
      (fun x ↦ (words (n x) (Layer.step dir (b' x) (R x) (p x))).symm)
  refine Issued.bound (Temp.localize (F:=Strand.Block.plan) (f:=job)
    (r:=fun x ↦ rowCost (n x)) (ys:=ys) ((Num.const 177).mul hs)
    hl hw g.prepare Strand.Block.measurePlan ?_) (fun x _ ↦ blockCost (ht x) _ _)
  intro β U q v a
  exact ⟨(((h.extend v).advance (v.number hs) (hb.extend v) (v.number hm)
    (fun y ↦ ht (q y)) a dir).write (v.number hs)).emit,hc.move v.size⟩

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
