import FastLedgerConvolveSound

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
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Convolve
open Line.ZTransform Strand Ledger.Axes
variable {d' e' r l b H A : ℕ} {dir : Bool}
variable {J : α → Job}

def Available (W : World α) (B : α → Task) :=
  ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    Num U.env i → (∀ y, i y < (B (q y)).span) →
    V U.env (fun y ↦ (B (q y)).input (i y))

structure Inputs (W : World α) (J : α → Job) : Prop extends Params W J where
  good : ∀ x, 2^32 ≤ W.N x → Sound (J x)
  readLeft : Available W (fun x ↦ (J x).left)
  readRight : Available W (fun x ↦ (J x).right)

namespace Inputs
variable (h : Inputs W J)
include h

theorem extend (v : Extends U W q) : Inputs U (fun y ↦ J (q y)) :=
  ⟨h.toParams.extend v,fun y hy ↦ h.good _ (by rw [← v.size];exact hy),
    fun w ↦ h.readLeft (w.trans v),fun w ↦ h.readRight (w.trans v)⟩

theorem left : Axes.Given W (fun x ↦ (J x).left) :=
  ⟨h.board,h.work,h.a.add (Num.const 1),fun x hx ↦ (h.good x hx).left⟩

theorem right : Axes.Given W (fun x ↦ (J x).right) :=
  ⟨h.board,h.work,h.b.add (Num.const 1),fun x hx ↦ (h.good x hx).right⟩

theorem inverse : Axes.Given W (fun x ↦ (J x).inverse) :=
  ⟨h.board,h.work,h.amplitude,fun x hx ↦ (h.good x hx).inverse (h.board.positive x)⟩

end Inputs

theorem execute {B : α → Task} (h : Axes.Given W B) (dir : Bool) (g : Available W B) :
    Issued W (fun x ↦ (Axes.completed dir).pack (B x)) (fun x ↦ Axes.budget (precision (W.N x)) (B x)) :=
  h.execute dir ⟨Num.const 1,h.amp,g⟩

theorem view {B : α → Task} (dir : Bool) (g : Packed W (Axes.completed dir) B)
    (hi : Num W.env n) (hl : ∀ x, n x < (B x).span) :
    V W.env (fun x ↦ ((B x).layer dir (B x).steps).vec (n x)) := by
  have ha : Codec.vec.ArrayView W (fun x ↦ (B x).output dir) := (Axes.result dir g).view
  refine (Strand.readAt ha hi).eq ?_
  intro x
  rw [Task.output,loadFn _ (hl x)]

end Convolve
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
