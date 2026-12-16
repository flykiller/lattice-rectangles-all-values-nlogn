import FastPanelWire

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

namespace Wire

theorem finiteNat {a : α → ℕ → ℕ} (h : ∀ i < k, Num W.env (fun x ↦ a x i)) :
    Num W.env (fun x ↦ ((List.range k).map (a x)).sum) := by
  induction k with
  | zero => exact Num.const 0
  | succ k ih =>
    apply ((ih (fun i hi ↦ h i (by omega))).add (h k (Nat.lt_succ_self _))).eq
    intro x
    simp [List.range_succ]

theorem finiteVec {a : α → ℕ → VecZ} (h : ∀ i < k, V W.env (fun x ↦ a x i)) :
    V W.env (fun x ↦ ((List.range k).map (a x)).sum) := by
  induction k with
  | zero => exact V.const 0
  | succ k ih =>
    apply ((ih (fun i hi ↦ h i (by omega))).add (h k (Nat.lt_succ_self _))).eq
    intro x
    simp [List.range_succ]

theorem sum {a : α → ℕ → Digits.Code} (h : ∀ i < k, Wire W (fun x ↦ a x i)) :
    Wire W (fun x ↦ Digits.combine (List.range k) (a x)) := by
  refine ⟨finiteNat (a := fun x i ↦ (a x i).bound) (fun i hi ↦ (h i hi).bound),?_⟩
  intro t ht
  simp only [Digits.combine,List.length_range]
  have hv := finiteVec (a := fun x i ↦ (a x i).eval (t x + extra k)) (k := k)
    (fun i hi ↦ (h i hi).eval _ (ht.add (Shift.const _)))
  exact hv.shrink (Z.const _)

end Wire

end Rectangles.Analysis.Digits.Fast.Panel
