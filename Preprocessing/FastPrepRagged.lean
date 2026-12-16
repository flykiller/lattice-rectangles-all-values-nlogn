import FastPrepLengths

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace Frame
variable {e : Codec γ} {B : α → Array (Array γ)} {deflt : γ}
variable {q : β → Item B} {idx : β → ℕ}

namespace Plan

theorem rowLinks (h : X.Plan n (e.array deflt) B) (hs : X.Short (e.array deflt) B)
    (hw : FixedWidth e k) : X.Links n (e.array deflt) B := by
  let b := fun y : Item B ↦ y.2.val < 1
  apply World.branchNum (b := b) (World.Codec.testLt h.rowNumber (Num.const 1))
  · apply (Num.const 0).eq
    intro y
    have ht : y.val.2.val < 1 := y.property
    rw [show y.val.2.val = 0 by omega]
    rfl
  · let q : Subtype (fun y ↦ ¬b y) → Item B := Subtype.val
    let idx := fun y ↦ (q y).2.val-1
    have hj : ∀ y, idx y < (q y).2.val := by
      intro y
      have hh : ¬ (q y).2.val < 1 := y.property
      unfold idx
      omega
    have hk : ∀ y, (q y).2.val = idx y+1 := by
      intro y
      have := hj y
      unfold idx at *
      omega
    have hi := (World.pullNum h.rowNumber q).sub (Num.const 1)
    have ho := h.previousLink hs hj hi
    have hu := h.previousSize hs hj hk hi
    apply (ho.add ((hu.add (hu.mul (Num.const k))).add (Num.const 1))).eq
    intro y
    have ht : idx y < (B (q y).1).size := (hj y).trans (q y).2.isLt
    have ha := Image.offsetNext (e.array deflt) ht
    change _ = _ + (e.arrayWords _).length at ha
    rw [hw.length] at ha
    exact ha.symm.trans (congrArg ((e.array deflt).offset (B (q y).1)) (hk y).symm)

end Plan
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
