import FastPrepRelocateLoop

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


namespace Relocate
open Cells.Setup.Frame Directory Assembly

theorem AtStart.installed (h : AtStart X) : (last X).Installed := by
  constructor
  · intro x _
    exact (Nat.le_add_right _ _).trans (baseBelow (X.N x))
  · intro x hx
    exact (finalRoom _).trans (h.extent x ⟨hx.large,hx.room⟩)
  · intro x hx i z hi
    have hg : X.slot 0 x < divisionSpace (X.N x) := gap hx.large (by decide)
    change X.indexed 0 (contents X) x (count X x) (divisionSpace (X.N x)+i) = z
    rw [indexed,Function.update_of_ne (by omega),contents,count,width,List.take_length]
    exact Image.inside hi _ _

noncomputable def finalFrame (X : Frame α) := last (active X)

theorem AtStart.move (h : AtStart X) :
    X.Builds (finalFrame X).data (fun x ↦ 3*width (X.N x)+1) ∧ (finalFrame X).Installed :=
  ⟨h.cache.compose (h.activeData.slide (pointers X)) (fun _ _ ↦ Nat.succ_pos _)
    (fun _ _ ↦ le_rfl),h.activeData.installed⟩

theorem AtStart.efficient (h : AtStart X) :
    X.Builds (finalFrame X).data (fun x ↦ X.N x*precision (X.N x)) := by
  obtain ⟨K,g⟩ := directoryBound.memory
  apply h.move.1.rescale (3*K+1)
  intro x hx
  have hn := hx.large
  have ht : width (X.N x) ≤ K*X.N x := g _ hn
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (precisionPos _)))
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  omega

end Relocate
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
