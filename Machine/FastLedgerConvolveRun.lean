import FastLedgerConvolveBudget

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

structure Ready (W : World α) (J : α → Job) : Prop where
  board : Board W (fun x ↦ (J x).shape)
  bits : UnitAt W (fun x ↦ (J x).bits)
  a : Num W.env (fun x ↦ (J x).a)
  b : Num W.env (fun x ↦ (J x).b)
  good : ∀ x, 2^32 ≤ W.N x → Sound (J x)
  load : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    UnitAt U (fun y ↦ (J (q y)).work) →
    Num U.env i → (∀ y, i y < (J (q y)).shape.size) →
    V U.env (fun y ↦ ((J (q y)).first (i y)).eval (J (q y)).work) ∧
    V U.env (fun y ↦ ((J (q y)).second (i y)).eval (J (q y)).work)

theorem Ready.inputs (h : Ready W J) (hd : Num W.env (fun x ↦ Tensor.delta (J x).shape)) :
    Inputs W J := by
  have hp : Params W J := ⟨h.board,h.bits,h.a,h.b,hd⟩
  exact ⟨hp,h.good,fun v hi hl ↦ (h.load v (hp.work.extend v) hi hl).1,
    fun v hi hl ↦ (h.load v (hp.work.extend v) hi hl).2⟩

theorem Ready.extend (h : Ready W J) (v : Extends U W q) : Ready U (fun y ↦ J (q y)) :=
  ⟨h.board.extend v,h.bits.extend v,v.number h.a,v.number h.b,
    fun y hy ↦ h.good _ (by rw [← v.size];exact hy),fun w ↦ h.load (w.trans v)⟩

theorem Ready.run (h : Ready W J) :
    Issued W (fun x ↦ recipe.pack (page (J x))) (fun x ↦ effort (precision (W.N x)) (J x)) := by
  refine Issued.next (F:=Codec.unsigned) (f:=fun x ↦ Tensor.delta (J x).shape)
    (ys:=fun x ↦ storage.pack (J x)) (r:=fun x ↦ time (precision (W.N x)) (J x))
    h.board.writeDelta FixedWidth.unsigned.measured ?_
  intro β U q v a
  have g := ((h.extend v).inputs a.view).issue
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at g
  exact g

theorem output (h : Packed W recipe (fun x ↦ page (J x))) (hi : Num W.env n) :
    V W.env (fun x ↦ load (J x).result (n x)) :=
  Strand.readAt (read (J:=J) h.split.2).view hi

end Convolve
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
