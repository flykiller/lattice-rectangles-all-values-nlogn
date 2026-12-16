import FastPanelInput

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

namespace Inputs
variable (h₀ : Inputs W)
include h₀

theorem workUnit (g : ℕ) : Shift W.env (fun x ↦ work (W.N x) g) := by
  apply Scale.unitOfLinear (a := fun N ↦ work N g)
    (((Num.const g).mul h₀.digits).add (Num.const 2))
  refine ⟨g+2,fun N _ ↦ ?_⟩
  have := RegularCount.precisionPos N
  simp only [work,Nat.add_mul]
  omega

theorem preloadUnit (g : ℕ) (ht : Shift W.env t) :
    Shift W.env (fun x ↦ preload (W.N x) g (t x)) :=
  ((((ht.add (Shift.const (extra (shorter g)))).add
    (Scale.unitOfExtra (((h₀.cap g).add (Num.const 1)).add (Num.const 1)))).add
    (Shift.const (4*shorter g))).add (Shift.const 9))

theorem storedUnit (g : ℕ) : Shift W.env (fun x ↦ storedBits (W.N x) g) :=
  h₀.preloadUnit g (h₀.workUnit g)

variable (ha : layout.view W a) (hs : Num W.env m) (hj : Num W.env n) (ht : Shift W.env t)
include ha hs hj ht

theorem displacementWire :
    Wire W (fun x ↦ displacement (W.N x) (t x) (a x).bank (m x) (n x)) := by
  have hp := pointWire ha.1 h₀.input hj (hs.mul hj) ht
  have hl := (hj.div h₀.fineStride).mul h₀.fineStride
  have hr := ((h₀.index hs hj).mul h₀.fineArc).add h₀.reverse
  exact (hp.sub (pointWire ha.1 h₀.input hl hr ht)).level (Num.const 1)

theorem tapWire (g : ℕ) (b : Bool) (k : ℕ) :
    Wire W (fun x ↦ tapped (W.N x) g (t x) (a x).panel (m x) (n x) b k) := by
  have hf := fetch ha.2 (hj.div h₀.fineStride) (h₀.index hs hj) b (Num.const k)
  exact (Wire.frozen ht hf).level (h₀.cap g)

theorem queryWire (g : ℕ) (b : Bool) :
    Wire W (fun x ↦ query (W.N x) g (t x) (a x) (m x) (n x) b) := by
  unfold query
  apply Wire.sum
  intro i _
  exact (h₀.tapWire ha hs hj ht g b i).mul ((h₀.displacementWire ha hs hj ht).pow i)

end Inputs

end Rectangles.Analysis.Digits.Fast.Panel
