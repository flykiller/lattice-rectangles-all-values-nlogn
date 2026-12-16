import FastLedgerAxesCompact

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
namespace Axes
open Line.ZTransform
variable {d' e' r l b H A u v z : ℕ} {dir : Bool}
open Strand
variable {S : α → Shape} {B : α → Task} {R : α → Layer} {b' : α → ℕ}

theorem Live.write (h : Live W n R) (hn : Num W.env n) :
    Writer W (fun x ↦ tape.pack (packet (n x) (R x))) (fun x ↦ 1+(1+(4*n x+1)+1)+1) := by
  refine Writer.join (Fields.single h.pitch.val).writer
    (Writer.join (Fields.single h.amp.val).writer ?_)
  refine Spectrum.vectorWrite (A:=fun x ↦ values (n x) (R x)) hn (fun _ ↦ Array.size_ofFn) ?_
  intro β U q i v hi hl
  refine (h.read v hi hl).eq ?_
  intro y
  rw [values,loadFn _ (hl y)]

theorem recover (g : Packed W memory (fun x ↦ stored (n x) (R x))) : Live W n R := by
  have hh : Packed W tape (fun x ↦ packet (n x) (R x)) := g.split.2
  have hu : Packed W Codec.vecList (fun x ↦ values (n x) (R x)) := hh.split.2.split.2
  refine ⟨hh.split.1.view,hh.split.2.split.1.view,?_⟩
  intro β U q i v hi hl
  have hd : Codec.vec.ArrayView U (fun y ↦ values (n (q y)) (R (q y))) := (hu.extend v).view
  refine (Strand.readAt hd hi).eq ?_
  intro y
  rw [values,loadFn _ (hl y)]

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
