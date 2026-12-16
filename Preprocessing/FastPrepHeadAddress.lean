import FastPrepHeadRank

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


namespace Charts
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' s' l' r' : α → ℕ}
variable {C' : α → ChartZ}
open Cells.Setup.Frame

variable {C : ChartZ} {D d l b : ℕ} {d' e' i' j' : α → ℕ}
open Transfer

namespace Head
open Line.Build Pages
variable {z : Build.Shape} {u : VecZ} {flip : Bool} {code : OrderCode} {z' : α → Build.Shape}
variable {u' : α → VecZ} {code' : α → OrderCode}
attribute [local irreducible] Words.boxBits Catalogue.weights Direction.table Direction.store

theorem Chosen.range (h : Chosen W C') :
    Writer W (fun x ↦ Codec.shape.pack ((packet (C' x)).address.first,
      (packet (C' x)).address.stop)) (fun x ↦ precision (W.N x)) := by
  apply (((h.search h.lo).writer).join (h.search h.hi).writer).rescale 3
  intro x _
  have := precisionPos (W.N x)
  omega

theorem Data.address (h : Data W C') :
    Emits W (fun x ↦ Codec.address.pack (packet (C' x)).address)
      (fun x ↦ precision (W.N x)) := by
  apply Emits.rescale (t := fun x ↦ precision (W.N x)+precision (W.N x)+1) _ 3
    (by intro x _; have := precisionPos (W.N x); omega)
  apply Emits.joinPacked (e := orientCodec) (a' := fun x ↦ select (C' x))
    (ys := fun x ↦ Codec.shape.pack ((packet (C' x)).address.first,(packet (C' x)).address.stop))
    (r := fun x ↦ precision (W.N x)) h.direction.emit fixed.measured
  intro β U q v s
  have t : Chosen U (fun x ↦ C' (q x)) := ⟨h.extend v,s.view.1,s.view.2⟩
  apply t.range.emit.bound
  intro x _
  rw [v.size]

theorem Data.header (h : Data W C') :
    Emits W (fun x ↦ Codec.header.pack
      (Level.header (W.N x) (Direction.store (W.N x) Direction.table) (C' x)))
      (fun x ↦ precision (W.N x)) := by
  have g : Fields W (fun x ↦ Codec.shape.pack (shape (C' x))) :=
    (Fields.single h.grid.x.val).join (Fields.single h.grid.y.val)
  apply ((Emits.joinRight g.writer h.address).eq ?_).rescale 3
  · intro x _
    have := precisionPos (W.N x)
    omega
  · intro x
    rw [actual (h.fits x)]
    rfl

end Head
end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
