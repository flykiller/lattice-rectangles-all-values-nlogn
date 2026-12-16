import FastPrepLimited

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
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

variable {δ : Type} {d : Codec δ} {a' : α → γ} {b' : α → δ} {deflt : γ}

namespace Plan
variable {q' : β → Item A} {idx : β → ℕ}

theorem priorLength (h : X.Plan n e A)
    (hs : Limited (X.before n) (fun x ↦ e.arrayWords (A x))) (hw : Measured e)
    (hj : ∀ y, idx y < (q' y).2.val) (hk : ∀ y, (q' y).2.val = idx y+1)
    (hi : Num ((X.partialRows n e A).world.pull q').env idx) :
    Num ((X.partialRows n e A).world.pull q').env
      (fun y ↦ (e.pack ((A (q' y).1)[idx y]'((hj y).trans (q' y).2.isLt))).length) := by
  let W := (X.partialRows n e A).world.pull q'
  let pos := fun y ↦ n (q' y).1+1+(A (q' y).1).size+e.offset (A (q' y).1) (idx y)
  have hn := (World.pullNum (h.rowView.number h.start) q').add (Num.const 1)
  have hc := World.pullNum (h.rowView.number h.size) q'
  have hv := hs.move (q := fun y ↦ (q' y).1) (U := W) (fun _ ↦ rfl)
  have hl := hv.get (n := idx) (fun y ↦ (hj y).trans (q' y).2.isLt)
  apply hw (n := pos)
  refine ⟨(hn.add hc).add (h.previousLink hs.short hj hi),hl.widths,?_⟩
  intro y m w M hx i z hz
  obtain ⟨hb,rfl,hm⟩ := hx
  have ht := h.room (q' y).1 ⟨hb.large,hb.room⟩
  have lb := h.low (q' y).1 ⟨hb.large,hb.room⟩
  have hu := offsetFits e (A (q' y).1) ⟨idx y,(hj y).trans (q' y).2.isLt⟩
  dsimp only at hu
  have hj' := (List.getElem?_eq_some_iff.mp hz).choose
  have hr : pos y+i < X.space (q' y).1 := by unfold pos; omega
  refine ⟨hr,?_⟩
  have he := hm.data _ (lb.trans (show n (q' y).1 ≤ pos y+i by unfold pos; omega)) hr
  apply he.trans
  apply congrArg (fun z : ℤ ↦ (z : Word w))
  change (X.data (q' y).1).arrayState _ _ _ (q' y).2.val _ = _
  conv => lhs; rw [hk y]
  exact Image.oldData _ _ _ _ hz

theorem measuredLinks (h : X.Plan n e A) (hs : Limited (X.before n) (fun x ↦ e.arrayWords (A x)))
    (hw : Measured e) : X.Links n e A := by
  let b := fun y : Item A ↦ y.2.val < 1
  apply World.branchNum (b := b) (World.Codec.testLt h.rowNumber (Num.const 1))
  · apply (Num.const 0).eq
    intro y
    have ht : y.val.2.val < 1 := y.property
    rw [show y.val.2.val = 0 by omega]
    rfl
  · let q : Subtype (fun y ↦ ¬b y) → Item A := Subtype.val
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
    have ho := h.previousLink hs.short hj hi
    have hu := h.priorLength hs hw hj hk hi
    apply (ho.add hu).eq
    intro y
    have ht : idx y < (A (q y).1).size := (hj y).trans (q y).2.isLt
    exact (Image.offsetNext e ht).symm.trans (congrArg (e.offset (A (q y).1)) (hk y).symm)

end Plan
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
