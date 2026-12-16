import FastPrepSearchWord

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
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Search
open Cells.Setup.Frame
variable {ι : Type} {E : α → ι → ℤ}
variable {t' : α → Array VecZ} {check : α → VecZ → Bool}
variable {d' a' b' i' j' : α → ℕ}
variable {test : VecZ → Bool} {D : Array VecZ} {a b d l : ℕ}

variable {S : α → Bounds} {c : α → Bool}

structure Pair (E : α → ι → ℤ) (S : α → Bounds) : Prop where
  left : Num E (fun x ↦ (S x).1)
  right : Num E (fun x ↦ (S x).2)

theorem Pair.select {p : α → Prop} [∀ x, Decidable (p x)] {T : α → Bounds}
    (b : Z E (fun x ↦ if p x then 1 else 0)) (h : Pair E S) (g : Pair E T) :
    Pair E (fun x ↦ if p x then S x else T x) := by
  refine ⟨(Num.select b h.left g.left).eq ?_,(Num.select b h.right g.right).eq ?_⟩
  all_goals intro x; by_cases h : p x <;> simp only [h,↓reduceIte]

theorem Pair.middle (h : Pair E S) : Num E (fun x ↦ middle (S x)) :=
  (h.left.add h.right).div (Num.const 2)

theorem Pair.active (h : Pair E S) :
    Z E (fun x ↦ if (S x).1 < (S x).2 then 1 else 0) :=
  (h.left.val.lt h.right.val).eq (by intro; simp only [Nat.cast_lt])

theorem Pair.probe (h : Pair E S) : Num E (fun x ↦ probe (S x)) :=
  Num.select h.active h.middle (Num.const 0)

theorem Pair.update (h : Pair E S) (a : Flag E c) :
    Pair E (fun x ↦ update (S x) (c x)) := by
  apply Pair.select h.active _ h
  exact Pair.select a ⟨h.middle.add (Num.const 1),h.right⟩ ⟨h.left,h.middle⟩

theorem encoded (hl : Num E n) (hd : Num E d') (h : Pair E S) :
    Num E (fun x ↦ encode (n x) (d' x) (S x)) :=
  let v := hl.add (Num.const 1)
  (v.mul ((v.mul hd).add h.left)).add h.right

theorem read (hl : Num E n) (hz : Num E p) :
    Pair E (fun x ↦ decode (n x) (p x)) ∧ Num E (fun x ↦ counter (n x) (p x)) :=
  let v := hl.add (Num.const 1)
  ⟨⟨(hz.div v).mod v,hz.mod v⟩,(hz.div v).div v⟩

theorem fields (hl : Num E (fun x ↦ (t' x).size))
    (hw : Num E (fun x ↦ word (check x) (t' x) (i' x))) :
    Pair E (fun x ↦ walk (check x) (t' x) (i' x)) ∧
    Num E (fun x ↦ depth (t' x)-i' x) := by
  have r := read hl hw
  simp only [(extract ..).1,(extract ..).2] at r
  exact r

end Search
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
