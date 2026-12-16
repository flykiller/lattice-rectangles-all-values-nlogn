import FastLedgerWindows
import FastCookRows

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 150000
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
namespace Windows
open Strand
variable {b H I J : α → ℕ} {a' b' d' e' r l : ℕ}
open Cook.Weights WindowDigits

structure Params (W : World α) (H : α → ℕ) : Prop extends ctx : Cook.Inputs W where
  height : UnitAt W H

namespace Params
variable (h : Params W H)
include h

theorem extend (v : Extends U W q) : Params U (fun y ↦ H (q y)) :=
  ⟨h.ctx.extend v,h.height.extend v⟩

theorem rootPos (x : α) : 0 < (W.N x).sqrt := by
  have := h.large x
  exact Nat.sqrt_pos.mpr (by omega)

theorem firstCell (hi : Num W.env I) (ht : ∀ x, I x < (W.N x).sqrt) :
    Fields W (fun x ↦ Cook.Weights.cells.pack (cell (W.N x) (H x) 0 (I x))) := by
  have hl : Z W.env (fun x ↦ if I x=0 then 2^(H x) else 0) := by
    apply (Z.select (hi.val.equal (Z.const 0)) h.height.unit.val (Z.const 0)).eq
    intro x
    by_cases hz : I x = 0 <;> simp [hz]
  simp only [startCell (ht _)]
  exact (Fields.vector ⟨hl,Z.const 0⟩).join (Fields.vector ⟨Z.const 0,hl⟩)

abbrev price := Cook.Weights.Params.price

theorem initial :
    Writer W (fun x ↦ lineCode.pack (lineAt (W.N x) (H x) 0))
      (fun x ↦ price (W.N x)) := by
  let A := fun x ↦ lineAt (W.N x) (H x) 0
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

theorem readAt (r : Packed W lineCode (fun x ↦ lineAt (W.N x) (H x) (J x)))
    (hi : Num W.env I) (ht : ∀ x, I x < (W.N x).sqrt) :
    Cook.Weights.cells.view W (fun x ↦ cell (W.N x) (H x) (J x) (I x)) := by
  have hr := Packed.getD (e:=Cook.Weights.cells) r hi (fun x => (ht x).trans_eq (lineSize ..).symm) (0,0)
  exact (hr.eq (fun x => readCell (ht x) ..)).view

theorem updateCell (h : Params W H) (hsin : Z W.env (fun x ↦ WindowDigits.sine (W.N x) (H x)))
    (r : Packed W lineCode (fun x ↦ lineAt (W.N x) (H x) (J x)))
    (hi : Num W.env I) (ht : ∀ x, I x < (W.N x).sqrt) :
    Fields W (fun x ↦ Cook.Weights.cells.pack (cell (W.N x) (H x) (J x+1) (I x))) := by
  have t : Z W.env (fun x ↦ WindowDigits.sine (W.N x) (H x)) := hsin
  have hv := readAt r hi ht
  have hp := readAt r (hi.sub (Num.const 1)) (fun x ↦ (Nat.sub_le _ _).trans_lt (ht x))
  have g : Z W.env (fun x ↦ if I x=0 then 1 else 0) := by
    apply (hi.val.equal (Z.const 0)).eq
    intro x; by_cases hz : I x = 0 <;> simp [hz]
  have x₁ := blendAt h.height.unit.val t hv.1.re hv.2.re
  have y₁ := blendAt h.height.unit.val t hv.1.im hv.2.im
  have x₂ := blendAt h.height.unit.val t hp.2.re hp.1.re
  have y₂ := blendAt h.height.unit.val t hp.2.im hp.1.im
  simp only [nextCell (ht _),pairStep]
  exact (Fields.vector ⟨x₁,y₁⟩).join (Fields.vector (V.select g (V.const 0) ⟨x₂,y₂⟩))

theorem updateRow (h : Params W H) (hsin : Z W.env (fun x ↦ WindowDigits.sine (W.N x) (H x)))
    (r : Packed W lineCode (fun x ↦ lineAt (W.N x) (H x) (J x))) :
    Writer W (fun x ↦ lineCode.pack (lineAt (W.N x) (H x) (J x+1)))
      (fun x ↦ Params.price (W.N x)) := by
  let A := fun x ↦ lineAt (W.N x) (H x) (J x+1)
  have hs : Num W.env (countOf A) := h.root.eq (fun x => (lineSize ..).symm)
  have he : ∀ x, Params.price (W.N x) = (1+3)*(A x).size+1 :=
    fun x => by rw [show (A x).size = _ from lineSize _ _ _];rfl
  rw [funext he]
  apply Writer.each (A:=A) (t:=fun _ => 1) (deflt:=(0,0)) fixed hs
  intro β U q i v hi hl
  have hk (y : β) : i y < (W.N (q y)).sqrt := (hl y).trans_eq (lineSize ..)
  have rr : Packed U lineCode (fun y ↦ lineAt (U.N y) (H (q y)) (J (q y))) :=
    (r.extend v).eq (fun y => by rw [v.size])
  apply (updateCell (h.extend v) ((v.scalar hsin).eq (fun y ↦ by rw [v.size])) (J:=fun y => J (q y)) rr hi
    (fun y ↦ (hk y).trans_eq (congrArg Nat.sqrt (v.size y).symm))).writer.eq
  intro y
  unfold A
  rw [v.size,readCell (hk y)]

end Windows
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
