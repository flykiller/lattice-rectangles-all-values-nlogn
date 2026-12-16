import FastPanelPrecision
import FastPrepCoeff
import FastReadRows
import FastCalcBounds
import FastCalcPacket
import FastReadBatch

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open CyclicRow.Ram.Flow.Cells CyclicRow.Ram.Flow.Cells.Calc CyclicRow.Ram.Flow.Cells.Setup
open CyclicRow.Ram.Flow.Cells.World
variable {α β : Type} {W : World α} {U : World β} {q : β → α}
variable {u v : α → Digits.Code} {f : α → VecZ} {m n h p t r' y : α → ℕ}
variable {g B H : ℕ} {a : α → Cache}

structure Wire (W : World α) (u : α → Digits.Code) : Prop where
  bound : Num W.env (fun x ↦ (u x).bound)
  eval : Approx W.env u

namespace Wire

theorem eq (hu : Wire W u) (he : ∀ x, u x = v x) : Wire W v := (funext he) ▸ hu

theorem num (hn : Num W.env n) : Wire W (fun x ↦ Digits.num (n x)) :=
  ⟨hn,Approx.number hn⟩

theorem level (hu : Wire W u) (hn : Num W.env n) :
    Wire W (fun x ↦ limit (u x) (n x)) := ⟨hn,hu.eval⟩

theorem frozen (ht : Shift W.env t) (hf : V W.env f) :
    Wire W (fun x ↦ Single.frozen (t x) (f x)) :=
  ⟨Num.const 1,Approx.frozen hf ht⟩

theorem add (hu : Wire W u) (hv : Wire W v) :
    Wire W (fun x ↦ Digits.add (u x) (v x)) :=
  ⟨hu.bound.add hv.bound,hu.eval.add hv.eval⟩

theorem sub (hu : Wire W u) (hv : Wire W v) :
    Wire W (fun x ↦ Digits.sub (u x) (v x)) :=
  ⟨hu.bound.add hv.bound,hu.eval.sub hv.eval⟩

theorem mul (hu : Wire W u) (hv : Wire W v) :
    Wire W (fun x ↦ Digits.mul (u x) (v x)) :=
  ⟨hu.bound.mul hv.bound,hu.eval.mul hv.eval
    (Scale.unitOfExtra ((hu.bound.add hv.bound).add (Num.const 1)))⟩

theorem inv (hu : Wire W u) (hn : Num W.env n) :
    Wire W (fun x ↦ Digits.inv (n x) (u x)) :=
  ⟨hn,hu.eval.inv (Scale.unitOfExtra (((Num.const 2).mul hn).mul hn))⟩

theorem pow (hu : Wire W u) (k : ℕ) :
    Wire W (fun x ↦ Digits.power (u x) k) := by
  induction k with
  | zero => exact num (Num.const 1)
  | succ k ih => exact (ih.mul hu).level (Num.const 1)

end Wire

end Rectangles.Analysis.Digits.Fast.Panel
