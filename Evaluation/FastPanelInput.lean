import FastPanelAccess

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

structure Inputs (W : World α) : Prop where
  input : Num W.env W.N
  root : Num W.env (fun x ↦ (W.N x).sqrt)

namespace Inputs
variable (h₀ : Inputs W)
include h₀

theorem digits : Num W.env (fun x ↦ precision (W.N x)) := Scale.precisionAt h₀.input

theorem modulus : Num W.env (fun x ↦ grid (W.N x)) := Scale.denominator h₀.input

theorem count : Num W.env (fun x ↦ share (W.N x)) :=
  (h₀.digits.add (Num.const 9)).div (Num.const 10)

theorem largeStep : Num W.env (fun x ↦ coarse (W.N x)) := h₀.count

theorem smallStep : Num W.env (fun x ↦ fine (W.N x)) := (Num.const 2).mul h₀.count

theorem stride (ht : Num W.env t) (hs : Scale.Sized W t) :
    Num W.env (fun x ↦ pitch (W.N x) (t x)) := by
  have hp := ((Num.const 2).mul h₀.digits).add (Num.const 69)
  exact (h₀.root.div ((Scale.shift ht hs).mul hp)).add (Num.const 1)

theorem coarseStride : Num W.env (fun x ↦ pitch (W.N x) (coarse (W.N x))) := by
  apply h₀.stride h₀.largeStep
  refine ⟨4,fun x _ ↦ ?_⟩
  have := RegularCount.precisionPos (W.N x)
  simp only [coarse,share]
  omega

theorem fineStride : Num W.env (fun x ↦ pitch (W.N x) (fine (W.N x))) := by
  apply h₀.stride h₀.smallStep
  refine ⟨8,fun x _ ↦ ?_⟩
  have := RegularCount.precisionPos (W.N x)
  simp only [fine,share]
  omega

theorem arcStride (ht : Num W.env t) (hs : Scale.Sized W t) :
    Num W.env (fun x ↦ arcPitch (W.N x) (t x)) :=
  (h₀.modulus.div (((Num.const 13).mul h₀.root).mul (Scale.shift ht hs))).add (Num.const 1)

theorem coarseArc : Num W.env (fun x ↦ arcPitch (W.N x) (coarse (W.N x))) := by
  apply h₀.arcStride h₀.largeStep
  refine ⟨4,fun x _ ↦ ?_⟩
  have := RegularCount.precisionPos (W.N x)
  simp only [coarse,share]
  omega

theorem fineArc : Num W.env (fun x ↦ arcPitch (W.N x) (fine (W.N x))) := by
  apply h₀.arcStride h₀.smallStep
  refine ⟨8,fun x _ ↦ ?_⟩
  have := RegularCount.precisionPos (W.N x)
  simp only [fine,share]
  omega

theorem offset : Num W.env (fun x ↦ band (W.N x)) :=
  (((Num.const 82).max ((Num.const 18).add
    (((Num.const 8).mul h₀.digits).div (Num.const 7)))).mul h₀.modulus).div h₀.root

theorem reverse : Num W.env (fun x ↦ back (W.N x)) :=
  h₀.modulus.sub (h₀.offset.mod h₀.modulus)

theorem index (hx : Num W.env m) (hy : Num W.env n) :
    Num W.env (fun x ↦ col (W.N x) (fine (W.N x)) (m x) (n x)) :=
  (((hx.mul hy).add h₀.offset).mod h₀.modulus).div h₀.fineArc

theorem amplitude (g : ℕ) : Num W.env (fun x ↦ mass (W.N x) g) :=
  h₀.root.mul ((h₀.root.add (Num.const 1)).pow (terms g+1))

theorem cap (g : ℕ) : Num W.env (fun x ↦ rangeBound (W.N x) g) :=
  (Num.const (terms g)).mul ((Num.const (2^terms g)).mul (h₀.amplitude g))

end Inputs

end Rectangles.Analysis.Digits.Fast.Panel
