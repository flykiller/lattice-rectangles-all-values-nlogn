import FastPrepNested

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

/-- Row starts are recovered from the previous row's offset and size.
    The input only supplies the size of the next row and its entries. -/
theorem nested (h : X.Plan n (e.array deflt) B) (hs : X.Short (e.array deflt) B)
    (hw : FixedWidth e k)
    (hc : Num ((X.newLink n (e.array deflt) B).before (position n (e.array deflt) B)).env
      (countOf (item B)))
    (step : let Y := X.newLink n (e.array deflt) B
            let p := position n (e.array deflt) B
            (Y.newLink p e (item B)).Saves (position p e (item B))
              (fun z ↦ e.pack (item (item B) z)) (fun _ ↦ j)) :
    X.Saves n (fun x ↦ (e.array deflt).arrayWords (B x))
      (fun x ↦ (j+4)*((e.array deflt).contents (B x)).length+1) := by
  have ho := h.rowLinks hs hw
  exact h.rowsTime ho hw (hw.array (h.inner ho hc) step)

theorem signedRows {V : α → Array (Array ℤ)}
    (h : X.Plan n (Codec.signed.array 0) V) (hs : X.Short (Codec.signed.array 0) V)
    (hc : Num ((X.newLink n (Codec.signed.array 0) V).before
      (position n (Codec.signed.array 0) V)).env (countOf (item V)))
    (hf : let Y := X.newLink n (Codec.signed.array 0) V
          let p := position n (Codec.signed.array 0) V
          Z ((Y.newLink p Codec.signed (item V)).before (position p Codec.signed (item V))).env
            (item (item V))) :
    X.Saves n (fun x ↦ (Codec.signed.array 0).arrayWords (V x))
      (fun x ↦ 5*((Codec.signed.array 0).contents (V x)).length+1) := by
  apply h.nested (j := 1) hs FixedWidth.signed hc
  have hi := h.inner (h.rowLinks hs FixedWidth.signed) hc
  exact (hi.locatedItem (FixedWidth.signed.links hi)).single hf

end Plan
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
