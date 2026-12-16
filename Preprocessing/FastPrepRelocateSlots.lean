import FastPrepRelocateBase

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

def Saved (X : Frame α) (j : ℕ) (u : ℕ → ℕ) :=
  ∀ x, X.Sound x → X.data x (X.slot j x) = (u (X.N x):ℤ)

structure Pointers (X : Frame α) : Prop where
  src : Saved X 1 fromAddr
  len : Saved X 2 width

def putNat (X : Frame α) (j : ℕ) (u : ℕ → ℕ) :=
  X.change (X.putAt (X.slot j) (fun x ↦ u (X.N x)))

theorem set (X : Frame α) (hj : j < 2^31) {u : ℕ → ℕ}
    (hu : Num X.world.env (fun x ↦ u (X.N x))) :
    X.Builds (putNat X j u).data (fun _ ↦ 1) := setSlot hj hu.val

theorem saved (X : Frame α) (j : ℕ) (u : ℕ → ℕ) : Saved (putNat X j u) j u :=
  fun _ _ ↦ Function.update_self ..

theorem Saved.other {u : ℕ → ℕ} (h : Saved X i u) (hj : i ≠ j) (v : ℕ → ℕ) :
    Saved (putNat X j v) i u := by
  intro x hx
  have he : X.slot i x ≠ X.slot j x := by unfold Frame.slot; omega
  change Function.update _ (X.slot j x) _ (X.slot i x) = _
  rw [Function.update_of_ne he]
  exact h _ ⟨hx.large,hx.room⟩

theorem AtStart.keep (s : AtStart X) (hj : j ≤ 2) (u : ℕ → ℕ) : AtStart (putNat X j u) :=
  Contains.keepField s (fun _ hx ↦ Or.inl (gap hx.large hj)) _

noncomputable def active (X : Frame α) := putNat (putNat X 1 fromAddr) 2 width

theorem pointers (X : Frame α) : Pointers (active X) :=
  ⟨(saved X 1 fromAddr).other (by decide : 1 ≠ 2) width,saved _ _ _⟩

theorem AtStart.activeData (s : AtStart X) : AtStart (active X) :=
  (s.keep (by decide : 1 ≤ 2) _).keep le_rfl _

theorem AtStart.cache (s : AtStart X) : X.Builds (active X).data (fun _ ↦ 1) := by
  have f := set X (by decide : 1 < 2^31) (u := fromAddr) s.span.start
  exact f.next (set (putNat X 1 fromAddr) (by decide) (u := width)
    (s.keep (by decide) fromAddr).length)

end Relocate
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
