import FastLedgerConvolve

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

structure Params (W : World α) (J : α → Job) : Prop where
  board : Board W (fun x ↦ (J x).shape)
  bits : UnitAt W (fun x ↦ (J x).bits)
  a : Num W.env (fun x ↦ (J x).a)
  b : Num W.env (fun x ↦ (J x).b)
  delta : Num W.env (fun x ↦ Tensor.delta (J x).shape)

namespace Params
variable (h : Params W J)
include h

theorem extend (v : Extends U W q) : Params U (fun y ↦ J (q y)) :=
  ⟨h.board.extend v,h.bits.extend v,v.number h.a,v.number h.b,v.number h.delta⟩

theorem growNum (hn : Num W.env n) :
    Num W.env (fun x ↦ grow (J x).shape (n x)) := (h.board.size.mul hn).add h.delta

theorem extra : UnitAt W (fun x ↦ (J x).extraBits) := by
  have ha := h.growNum (h.a.add (Num.const 1))
  have hb := h.growNum (h.b.add (Num.const 1))
  have he := h.growNum (Num.const 1)
  exact UnitAt.guard ((h.growNum (((Num.const 1).add (ha.mul he)).add
    (he.mul (hb.add he)))).add (Num.const 1))

theorem work : UnitAt W (fun x ↦ (J x).work) := h.bits.add h.extra

theorem amplitude : Num W.env (fun x ↦ (J x).amplitude) :=
  ((h.growNum (h.a.add (Num.const 1))).mul (h.growNum (h.b.add (Num.const 1)))).add (Num.const 1)

theorem finalNum : Num W.env (fun x ↦ (J x).maxAmp) := h.growNum h.amplitude

end Params

theorem finishNum {a : α → VecZ} (h : Params W J) (hv : V W.env a) :
    V W.env (fun x ↦ Tensor.finish (J x).shape.size (J x).work
      (J x).maxAmp (J x).extraBits (a x)) := by
  have hu : Panel.Wire W (fun x ↦ liftZ (J x).work (J x).maxAmp (a x)) :=
    ⟨h.finalNum,fun _ hk ↦ ((V.mk hk.val (Z.const 0)).mul hv).shrink h.work.unit.val⟩
  have hd := (Panel.Wire.num h.board.size).inv (Num.const 1)
  exact ((hu.mul hd).eval _ h.work.unit).shrink h.extra.unit.val

end Convolve
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
