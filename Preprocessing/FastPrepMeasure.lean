import FastPrepLeafComplete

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

/-- The length can be recovered in constant time from the record itself. -/
def Measured (e : Codec γ) : Prop :=
  ∀ {α : Type} {W : World α} {n : α → ℕ} {a' : α → γ},
    W.Span n (fun x ↦ e.pack (a' x)) → Num W.env (fun x ↦ (e.pack (a' x)).length)

theorem FixedWidth.measured (h : FixedWidth e k) : Measured e := by
  intro α W n a' _
  exact (Num.const k).eq (fun x ↦ (h (a' x)).symm)

namespace Measured

theorem via (h : Measured e) (j : δ → γ) : Measured (e.via j) := by
  intro α W n a' g
  exact h (a' := fun x ↦ j (a' x)) g

theorem pair (h : Measured d) (e : Codec γ) : Measured (e.pair d) := by
  intro α W n v g
  have ht : W.Span n (fun x ↦ join (e.pack (v x).1) (d.pack (v x).2)) := g
  have hl : Num W.env (fun x ↦ (e.pack (v x).1).length) := ht.head
  have hr := h (a' := fun x ↦ (v x).2) ht.split.2
  exact ((hl.add hr).add (Num.const 1)).eq (fun x ↦ (e.pairLength d (v x)).symm)

theorem last (h : Measured e) (g : W.Span n (fun x ↦ e.arrayWords (A x)))
    (hs : ∀ x, 0 < (A x).size) :
    Num W.env (fun x ↦ (e.arrayWords (A x)).length) := by
  have ht := Codec.arraySize g
  let idx := fun x ↦ (A x).size-1
  have hi : ∀ x, idx x < (A x).size := fun x ↦ Nat.sub_lt (hs x) (by decide)
  have hl : Num W.env (fun x ↦ (e.offsets (A x)).length) :=
    ht.eq (fun x ↦ (e.offsetsLength _).symm)
  unfold Codec.arrayWords at g
  have hh : Num W.env (fun x ↦ e.offset (A x) (idx x)) :=
    g.tail.fst.read (ht.sub (Num.const 1)) (fun x ↦ e.offsetsGet (A x) (hi x))
  have hs' := h (a' := fun x ↦ (A x)[idx x]'(hi x))
    ((g.tail.snd hl).slice hh (fun x _ _ hj ↦ e.contentsGet _ (hi x) hj))
  apply ((ht.add (hh.add hs')).add (Num.const 1)).eq
  intro x
  rw [e.arrayLength,← Image.offsetNext e (hi x),show idx x+1 = (A x).size from
    Nat.sub_add_cancel (hs x)]
  simp only [Codec.offset,Codec.contents,List.take_of_length_le (show (A x).toList.length ≤ (A x).size by simp)]

end Measured
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
