import FastPrepReduceTrace

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 128000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Reduction
open TransferWidth (Scalar)
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' d : α → ℕ}
variable {a₀ D₀ : ℤ} {u₀ v₀ : VecZ} {L H : ℕ}

variable {s' : α → State} {b : α → Bool}

structure View (E : α → ι → ℤ) (s' : α → State) : Prop where
  left : V E (fun x ↦ (s' x).u)
  right : V E (fun x ↦ (s' x).v)
  done : Flag E (fun x ↦ (s' x).done)

theorem Data.shear (h : Data E a' D' m') (a : V E u') (b : V E v') :
    V E (fun x ↦ shear (a' x) (D' x) (m' x) (u' x) (v' x)) :=
  ⟨b.re.sub ((h.pivot a b).mul a.re),b.im.sub ((h.pivot a b).mul a.im)⟩

theorem Data.finish (h : Data E a' D' m') (a : V E u') (b : V E v') :
    Flag E (fun x ↦ finish (a' x) (D' x) (m' x) (u' x) (v' x)) :=
  Sorting.flagLe ((Z.const 3).mul (h.norm a)) ((Z.const 4).mul (h.norm b))

theorem View.select {r : α → State} (t : Flag E b) (h : View E s') (g : View E r) :
    View E (fun x ↦ if b x then s' x else r x) := by
  constructor
  · apply (V.select t h.left g.left).eq
    intro x
    cases hb : b x <;> simp
  · apply (V.select t h.right g.right).eq
    intro x
    cases hb : b x <;> simp
  · apply (Z.select t h.done g.done).eq
    intro x
    cases hb : b x <;> simp [hb]

theorem Data.tick (h : Data E a' D' m') (g : View E s') :
    View E (fun x ↦ tick (a' x) (D' x) (m' x) (s' x)) := by
  have hw := h.shear g.left g.right
  apply View.select g.done g
  apply View.select (h.finish g.left hw)
  · exact ⟨g.left,hw,(Z.const 1).eq (by intro; simp)⟩
  · exact ⟨hw,g.left.neg,(Z.const 0).eq (by intro; simp)⟩

end Reduction
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
