import FastBrushRoll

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
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Roll
open Chunk Canopy
open Line.ZTransform (load)
variable {b : ℕ} {ord : Bool} {I B J : α → ℕ}

theorem narrow (hb : ∀ x, B x ≤ rounds (W.N x)) (ord : Bool) :
    Limited W (fun x ↦ Codec.vecList.pack (column (W.N x) (B x) ord)) := by
  let L := fun N ↦ 113*precision N+1642
  have hw : BSize.Linear L := (BSize.Linear.bit.mul 113).add (BSize.Linear.fixed 1642)
  obtain ⟨c,hc⟩ := BSize.cost ((LogWidth.fixed 8).mul BSize.identity)
    (hw.power.add (LogWidth.fixed 2))
  refine ⟨c,fun x hx ↦ Enclosed.up ?_ (hc _ hx)⟩
  apply Enclosed.arrayD (d:=Codec.vec) 0 _
    ((columnSize (W.N x) (B x) ord).trans_le (Cook.Phases.mainSize _ hx))
  intro i hi
  have hl := hi.trans_eq (columnSize ..)
  have he := Exact.fromFits (Chunk.bounded hx ord (hb x) i) le_rfl
  rw [← value _ _ _ hl] at he
  exact BSize.vecWord he

theorem limited (h : Cook.Inputs W) (hb : ∀ x, B x ≤ rounds (W.N x)) :
    Limited W (fun x ↦ code.pack (page (W.N x) (B x))) :=
  Temp.limited (available h) (Spectrum.mergeBound (narrow hb false) (narrow hb true))

theorem compact (h : Cook.Inputs W) :
    ∃ c, ∀ x, 2^32 ≤ W.N x → ∀ i ≤ rounds (W.N x),
      Enclosed (2^(c*precision (W.N x))) (code.pack (page (W.N x) i)) := by
  let I := {p : α × ℕ // p.2 ≤ rounds (W.N p.1)}
  let q : I → α := fun y ↦ y.val.1
  let i : I → ℕ := fun y ↦ y.val.2
  have v := Estimate.over W q i
  obtain ⟨c,hc⟩ := limited (B:=i) (h.extend v) (fun y ↦ y.property)
  exact ⟨c,fun x hx j hj ↦ hc ⟨(x,j),hj⟩ hx⟩

theorem bound (hn : 2^32 ≤ N) : length N ≤ 905*N := by
  have := Cook.Phases.mainSize _ hn
  unfold length Portion.capacity count
  omega

end Roll
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
