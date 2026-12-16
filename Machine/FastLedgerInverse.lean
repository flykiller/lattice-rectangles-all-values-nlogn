import FastLedgerForward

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
open Line.ZTransform
namespace Strand
open Spectrum
variable {S : α → Spec}
variable {F : α → LineData} {u v : α → Digits.Code}

theorem fromStored {a b : α → ℕ} {B : α → Buffer} (hm : UnitAt W p)
    (ha : Num W.env a) (hb : UnitAt W b) (hi : Num W.env n)
    (hv : Packed W Codec.vecList (fun x ↦ (B x).data)) :
    Panel.Wire W (fun x ↦ Blue.fromBuffer (p x) (a x) (b x) (B x) (n x)) := by
  refine ⟨hm.power.mul (ha.add (Num.const 1)),?_⟩
  have he : Codec.vec.ArrayView W (fun x ↦ (B x).data) := hv.view
  intro t ht
  exact ((readAt he hi).shrink (hm.margin ha).unit.val).shrink (hb.unit.sub ht).val

namespace ReadyLine
variable (h : ReadyLine W F)
include h

theorem pointwise (hl : Packed W Codec.vecList (fun x ↦ (F x).left.data))
    (hr : Packed W Codec.vecList (fun x ↦ (F x).right.data)) (hi : Num W.env n) :
    V W.env (fun x ↦ ((F x).dot (n x)).eval (F x).cfg.zBits) := by
  have l := fromStored (B:=fun x ↦ (F x).left) h.setup.level h.setup.amp h.setup.G hi hl
  have r := fromStored (B:=fun x ↦ (F x).right) h.setup.level (Num.const 0) h.setup.G hi hr
  exact (l.mul r).eval _ h.setup.zBits.unit

theorem third (hl : Packed W Codec.vecList (fun x ↦ (F x).left.data))
    (hr : Packed W Codec.vecList (fun x ↦ (F x).right.data)) :
    Access W (fun x ↦ (F x).third) :=
  stageRun (a:=fun x ↦ (F x).cfg.prod) (p':=fun x ↦ (F x).cfg.L-1) (t:=fun x ↦ (F x).cfg.H)
    (f:=fun x ↦ (F x).dot) h.setup.level h.setup.zBits
    (fun v ↦ (h.phases.extend v).view.2.2.1)
    (fun v hi _ ↦ (h.extend v).pointwise (hl.extend v) (hr.extend v) hi)

theorem final (hz : Packed W Codec.vecList (fun x ↦ (F x).inverse.data))
    (hi : Num W.env n) (hl : ∀ x, n x < (F x).cfg.length) :
    V W.env (fun x ↦ (F x).finish (n x)) := by
  have hu := fromStored (B:=fun x ↦ (F x).inverse) h.setup.level h.setup.prod h.setup.H
    (h.setup.length.add hi) hz
  have hq := hu.mul ((Panel.Wire.num h.setup.L).inv (Num.const 1))
  have hv : Codec.vec.ArrayView W (fun x ↦ (F x).cfg.back) := h.phases.view.2.2.2.2.1
  have hf : V W.env (fun x ↦ (Digits.phase (2*(F x).cfg.length) (n x^2)).eval
      (F x).cfg.lastBits) := by
    refine (readAt hv hi).eq ?_
    intro x
    have he : n x < (F x).cfg.L := (hl x).trans_le ((by omega : (F x).cfg.length ≤
      2*(F x).cfg.length).trans (Blue.lengthBound (h.setup.pos x)).1)
    rw [Spec.back,Spec.square,ZTransform.loadFn _ he]
  exact product (u:=fun x ↦ Digits.phase (2*(F x).cfg.length) (n x^2))
    (v:=fun x ↦ Digits.divide
      (Blue.fromBuffer (F x).cfg.m (F x).cfg.prod (F x).cfg.H (F x).inverse
        ((F x).cfg.length + n x)) (F x).cfg.L)
    h.setup.bits.unit (Num.const 1) hq.bound hf (hq.eval _ h.setup.lastBits.unit)

end ReadyLine
end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
