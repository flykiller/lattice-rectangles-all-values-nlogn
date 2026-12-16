import FastCanopyCoarse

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
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

namespace Slow
variable {u v : α → Digits.Code} {z : α → VecZ}

theorem level (hu : Generator W u) (hn : Num (SeriesWork.env W) n) :
    Generator W (fun x ↦ Digits.limit (u x) (n x)) := ⟨hn,hu.eval⟩

theorem frozen (ht : Shift W.env t) (hz : V W.env z) :
    Generator W (fun x ↦ Single.frozen (t x) (z x)) :=
  ⟨Num.const 1,Approx.frozen ⟨scalar hz.re,scalar hz.im⟩ (scalar ht.val)⟩

theorem pow (hu : Generator W u) (k : ℕ) :
    Generator W (fun x ↦ Digits.power (u x) k) := by
  induction k with
  | zero => exact Generator.num (Num.const 1)
  | succ k ih => exact level (ih.mul hu) (Num.const 1)

theorem finiteNat {a : α → ℕ → ℕ} (h : ∀ i < k, Num (SeriesWork.env W) (fun x ↦ a x i)) :
    Num (SeriesWork.env W) (fun x ↦ ((List.range k).map (a x)).sum) := by
  induction k with
  | zero => exact Num.const 0
  | succ k ih =>
    apply ((ih (fun i hi ↦ h i (by omega))).add (h k (Nat.lt_succ_self _))).eq
    intro x
    simp [List.range_succ]

theorem finiteVec {a : α → ℕ → VecZ} (h : ∀ i < k, V (SeriesWork.env W) (fun x ↦ a x i)) :
    V (SeriesWork.env W) (fun x ↦ ((List.range k).map (a x)).sum) := by
  induction k with
  | zero => exact V.const 0
  | succ k ih =>
    apply ((ih (fun i hi ↦ h i (by omega))).add (h k (Nat.lt_succ_self _))).eq
    intro x
    simp [List.range_succ]

theorem sum {a : α → ℕ → Digits.Code} (h : ∀ i < k, Generator W (fun x ↦ a x i)) :
    Generator W (fun x ↦ Digits.combine (List.range k) (a x)) := by
  refine ⟨finiteNat (a:=fun x i ↦ (a x i).bound) (fun i hi ↦ (h i hi).bound),?_⟩
  intro t ht
  simp only [Digits.combine,List.length_range]
  have hv := finiteVec (a:=fun x i ↦ (a x i).eval (t x + Digits.extra k)) (k:=k)
    (fun i hi ↦ (h i hi).eval _ (ht.add (Shift.const _)))
  exact hv.shrink (Z.const _)

end Slow
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
