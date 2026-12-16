import FastCookSpace
import FastPrepPriorEmit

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
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Safe WindowDigits
namespace Weights
variable {b : ℕ → ℕ} {B I J : α → ℕ} {H : ℕ}

structure Params (W : World α) (b : ℕ → ℕ) : Prop extends ctx : Cook.Inputs W where
  bits : Num W.env (fun x ↦ b (W.N x))
  width : BSize.Linear b

namespace Params
variable (h : Params W b)
include h

theorem extend (v : Extends U W q) : Params U b :=
  ⟨h.ctx.extend v,(v.number h.bits).eq (fun y ↦ congrArg b (v.size y).symm),h.width⟩

theorem count : Num W.env (fun x ↦ scaleAt b (W.N x)) :=
  (h.bits.add h.digits).add (Num.const 6)

theorem shift : Shift W.env (fun x ↦ scaleAt b (W.N x)) :=
  Scale.unitOfLinear (a:=scaleAt b) h.count (scaleLinear h.width)

theorem makeTrig : Tapes.Makes W (trig b) := by
  have t := sineAt h.ctx (B:=fun x ↦ scaleAt b (W.N x)) (scalar h.shift.val)
  apply (Frame.Values.single t).writer.emit.bound
  intro x hn
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem rootPos (x : α) : 0 < (W.N x).sqrt := by
  have := h.large x
  exact Nat.sqrt_pos.mpr (by omega)

theorem firstCell (hi : Num W.env I) (ht : ∀ x, I x < (W.N x).sqrt) :
    Fields W (fun x ↦ cells.pack (cell (W.N x) (scaleAt b (W.N x)) 0 (I x))) := by
  have hl : Z W.env (fun x ↦ if I x=0 then 2^(scaleAt b (W.N x)) else 0) := by
    apply (Z.select (hi.val.equal (Z.const 0)) h.shift.val (Z.const 0)).eq
    intro x
    by_cases hz : I x = 0 <;> simp [hz]
  simp only [startCell (ht _)]
  exact (Fields.vector ⟨hl,Z.const 0⟩).join (Fields.vector ⟨Z.const 0,hl⟩)

def price (N : ℕ) := 4*N.sqrt+1

theorem initial :
    Writer W (fun x ↦ lineCode.pack (lineAt (W.N x) (scaleAt b (W.N x)) 0))
      (fun x ↦ price (W.N x)) := by
  let A := fun x ↦ lineAt (W.N x) (scaleAt b (W.N x)) 0
  have hs : Num W.env (countOf A) := h.root.eq (fun x => (lineSize ..).symm)
  have he : ∀ x, price (W.N x) = (1+3)*(A x).size+1 :=
    fun x => by rw [show (A x).size = _ from lineSize _ _ _];rfl
  rw [funext he]
  apply Writer.each (A:=A) (t:=fun _ => 1) (deflt:=(0,0)) fixed hs
  intro β U q i v hi hl
  have hk (y : β) : i y < (W.N (q y)).sqrt := (hl y).trans_eq (lineSize ..)
  apply ((h.extend v).firstCell hi (fun y ↦ (hk y).trans_eq (congrArg Nat.sqrt (v.size y).symm))).writer.eq
  intro y
  unfold A
  rw [v.size,readCell (hk y)]

end Params
end Weights
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
