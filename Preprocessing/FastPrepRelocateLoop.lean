import FastPrepRelocateSafe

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

theorem written (X : Frame α) (hx : X.Sound x) (hi : i < width (X.N x)) :
    Function.update (X.indexed 0 (contents X) x i) (divisionSpace (X.N x)+i)
      ((words (X.N x))[i]'hi) =
    X.indexed 0 (fun x j ↦ contents X x (j+1)) x i := by
  have g : X.slot 0 x < divisionSpace (X.N x) := gap hx.large (by decide)
  have he : divisionSpace (X.N x)+i ≠ X.slot 0 x := by omega
  change i < (words (X.N x)).length at hi
  simp only [indexed,contents,Copy.part hi,Image.append,Image.single,List.length_take,
    min_eq_left hi.le]
  rw [Function.update_comm he]

theorem AtStart.advance (h : AtStart X) (g : Pointers X) :
    (current X).Builds (X.afterStep 0 (count X) (contents X)).data (fun _ ↦ 1) := by
  have hp : Pointers (current X) := g.stage (count X) 0
  have hi : Num (current X).world.env (fun y ↦ y.2.val) :=
    counter (X := X) (d := count X) (S := contents X) (by decide) hp.length
  have ha : (current X).Address (fun y ↦ divisionSpace ((current X).N y)+y.2.val) := by
    intro y hy
    obtain ⟨a,b,c⟩ := h.bounds y hy
    exact ⟨a,b.trans_lt c⟩
  apply (Frame.write ha ((destination _).add hi) (h.get g hi)).eq
  intro y hy i _ _
  exact congrFun (written X (x := y.1) ⟨hy.large,hy.room⟩ y.2.isLt) i

noncomputable def last (X : Frame α) :=
  X.change (fun x ↦ X.indexed 0 (contents X) x (count X x))

theorem AtStart.slide (h : AtStart X) (g : Pointers X) :
    X.Builds (last X).data (fun x ↦ 3*count X x+1) := by
  apply counted (d := count X) (j := 0) (S := contents X) (cost := fun _ _ ↦ 1)
    (uses := fun _ i ↦ 3*i) (by decide) (fun _ ↦ rfl)
  · exact (g.stage (fun x ↦ count X x+1) 0).length
  · exact (g.stage (count X) 1).length
  · exact h.advance g
  · intro x _ i _
    omega

end Relocate
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
