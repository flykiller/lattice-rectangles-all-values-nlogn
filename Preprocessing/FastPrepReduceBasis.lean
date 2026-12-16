import FastPrepReduceProgram

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Charts
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' s' l' r' : α → ℕ}
variable {C' : α → ChartZ}
open Cells.Setup.Frame

structure Input (W : World α) (s' m' : α → ℕ) : Prop where
  grid : Grid W.env W.N s'
  length : Num W.env m'
  pos : ∀ x, 0 < m' x
  large : ∀ x, 2^32 ≤ W.N x

namespace Input

theorem cells (h : Input W s' m') :
    Z W.env (fun x ↦ Strip.cellCount (W.N x) (m' x)) :=
  ((Z.const 16).mul h.grid.root.val).mul h.length.val

theorem data (h : Input W s' m') :
    Reduction.Data W.env (fun x ↦ Strip.slopeNum (W.N x) (s' x) (m' x))
      (fun x ↦ Strip.scale (W.N x) (m' x)) m' :=
  ⟨((Z.const 2).mul ((h.grid.sample.val.mul h.cells).div h.grid.modulus)).add (Z.const 1),
    (Z.const 2).mul h.cells,h.length⟩

theorem longer (h : Input W s' m') :
    Reduction.Data (env W) (fun x ↦ Strip.slopeNum (W.N x) (s' x) (m' x))
      (fun x ↦ Strip.scale (W.N x) (m' x)) m' :=
  ⟨scalar h.data.slope,scalar h.data.scale,number h.data.size⟩

theorem scalePos (h : Input W s' m') (x : α) : 0 < Strip.scale (W.N x) (m' x) := by
  have hh := h.large x
  have hu : 0 < (W.N x).sqrt := Nat.sqrt_pos.mpr (by omega)
  have := h.pos x
  unfold Strip.scale Strip.cellCount
  positivity

theorem basis (h : Input W s' m') :
    V (env W) (fun x ↦ (Strip.basis (W.N x) (s' x) (m' x)).1) ∧
    V (env W) (fun x ↦ (Strip.basis (W.N x) (s' x) (m' x)).2) := by
  have hc := (Num.const 3).mul ((number h.grid.precision).add (Num.const 5))
  have hs : Scale.Sized W (fun x ↦ precision (W.N x)) := ⟨1,by simp⟩
  have u := h.longer.run hc (scaleMul (scaleAdd hs 5) 3) h.scalePos h.pos
  constructor
  · apply u.left.eq
    intro x
    rw [Strip.basis,← Reduction.same]
    rfl
  · apply u.right.eq
    intro x
    rw [Strip.basis,← Reduction.same]
    rfl

end Input
end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
