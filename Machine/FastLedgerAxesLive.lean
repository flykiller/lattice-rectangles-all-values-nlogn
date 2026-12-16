import FastLedgerAxesControl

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

structure Live (W : World α) (n : α → ℕ) (R : α → Layer) : Prop where
  pitch : Num W.env (fun x ↦ (R x).pitch)
  amp : Num W.env (fun x ↦ (R x).amp)
  read : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    Num U.env i → (∀ y, i y < n (q y)) → V U.env (fun y ↦ (R (q y)).vec (i y))

theorem Live.extend (h : Live W n R) (v : Extends U W q) :
    Live U (fun y ↦ n (q y)) (fun y ↦ R (q y)) :=
  ⟨v.number h.pitch,v.number h.amp,fun w ↦ h.read (w.trans v)⟩

def block (R : Layer) (N H m : ℕ) : Strand.Block :=
  ⟨⟨m,R.amp,H⟩,N/m,fun r ↦ R.line m r.val⟩

theorem Live.ready (h : Live W n R) (hs : Num W.env n) (hb : UnitAt W b')
    (hm : Num W.env p) (ht : ∀ x, Tile (n x) (R x).pitch (p x)) :
    Strand.Block.Inputs W (fun x ↦ block (R x) (n x) (b' x) (p x)) := by
  refine ⟨⟨hm,h.amp,hb,fun x ↦ (ht x).width⟩,hs.div hm,fun x ↦ (ht x).rows,?_⟩
  intro β U q r i v hr hi
  have hd := v.number h.pitch
  exact h.read v ((hr.mod hd).add (hd.mul (hi.add ((v.number hm).mul (hr.div hd)))))
    (fun y ↦ (ht (q y)).toCell (r y).isLt (i y).isLt)

theorem Live.advance (h : Live W n R) (hs : Num W.env n) (hb : UnitAt W b')
    (hm : Num W.env p) (ht : ∀ x, Tile (n x) (R x).pitch (p x))
    (g : Packed W Strand.Block.plan (fun x ↦ block (R x) (n x) (b' x) (p x))) (dir : Bool) :
    Live W n (fun x ↦ Layer.step dir (b' x) (R x) (p x)) := by
  refine ⟨h.pitch.mul hm,growth hm h.amp,?_⟩
  intro β U q i v hi hl
  have hd := v.number h.pitch
  have hv := v.number hm
  have uu := ((h.ready hs hb hm ht).extend v).evaluate
    (r:=fun y ↦ ⟨_,(ht (q y)).toRow (hl y)⟩) (i:=fun y ↦ ⟨_,(ht (q y)).toColumn (i y)⟩)
    (g.extend v) dir ((hi.mod hd).add (hd.mul ((hi.div hd).div hv))) ((hi.div hd).mod hv)
  exact uu.eq (by intro y; simp only [Layer.step,dite_eq_left (ht (q y)).width];rfl)

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
