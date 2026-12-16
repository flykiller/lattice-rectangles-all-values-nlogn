import FastPrepInitial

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

open World World.Directory
namespace Initial
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt Radial.points


variable {z : ℤ}

theorem left {d e : Codec ℕ} (h : (d.pack N)[i]? = some z) :
    ((d.both e).pack N)[i+1]? = some z := by
  change (d.pack N ++ e.pack N)[i]? = _
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]

theorem headerWords (h : (Codec.headerFields.pack N)[i]? = some z) :
    (words N)[3+i]? = some z := by
  rw [show 3+i = i+1+1+1 by omega]
  exact left (d := (Codec.headerFields.both Codec.commonFields).both
    ((Codec.points.via Radial.points).both (Codec.rowTables.via queryRows)))
    (e := Codec.modes (fun w ↦ Codec.modes (byMode w)))
    (left (e := (Codec.points.via Radial.points).both (Codec.rowTables.via queryRows))
      (left (e := Codec.commonFields) h))

def first := startFrame.rooted.after origin (fun x ↦ Codec.headerFields.pack x.N)

theorem firstCost : startFrame.Builds first.data (fun x ↦ 2*x.N.sqrt+1) := by
  have hh := startFrame.rootSaved.header headerLocated (fun _ _ ↦ Nat.le_add_right _ _)
  exact startFrame.findRoot.compose hh (fun _ _ ↦ le_rfl) (fun _ _ ↦ Nat.succ_pos _)

theorem firstView : Codec.headerFields.view first.world Input.N :=
  (startFrame.rootSaved.headerReady headerLocated (fun _ _ ↦ Nat.le_add_right _ _)).2

theorem firstContains :
    first.Contains origin (fun x ↦ Codec.headerFields.pack x.N) :=
  startFrame.rooted.contains _ _ headerLocated.low headerLocated.high

def HeaderStored (N : ℕ) (M : Mem w) :=
  ∀ (i : ℕ) (z : ℤ), (Codec.headerFields.pack N)[i]? = some z →
    (words N)[3+i]? = some z ∧ M (divisionSpace N+3+i) = (z:Word w)

theorem firstMatches {x : Input} (hm : first.Matches x M) (hx : startFrame.Sound x) :
    HeaderStored x.N M := by
  intro i z hi
  have hu : first.Sound x := ⟨hx.large,hx.room⟩
  have hl := firstContains.low x hu
  have hh := firstContains.high x hu
  have ht := (List.getElem?_eq_some_iff.mp hi).choose
  have he := hm.data (origin x+i) (hl.trans (Nat.le_add_right _ _))
    ((Nat.add_lt_add_left ht _).trans_le hh)
  rw [firstContains.same _ hu _ _ hi] at he
  exact ⟨headerWords hi,he⟩

end Initial
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
