import FastPrepMatrixEntry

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


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


namespace Generator
attribute [local irreducible] LeafBank.scaleDepth LeafBank.expCode


theorem eq (hu : Generator W u') (he : ∀ x, u' x = v' x) : Generator W v' :=
  (funext he) ▸ hu

theorem select {q : α → Prop} [∀ x, Decidable (q x)]
    (hp : Z (env W) (fun x ↦ if q x then 1 else 0))
    (hu : Generator W u') (hv : Generator W v') :
    Generator W (fun x ↦ if q x then u' x else v' x) := by
  constructor
  · exact (Num.select hp hu.bound hv.bound).eq
      (fun x ↦ by by_cases h : q x <;> simp only [h,↓reduceIte])
  · intro l hl
    exact (V.select hp (hu.eval _ hl) (hv.eval _ hl)).eq
      (fun x ↦ by by_cases h : q x <;> simp only [h,↓reduceIte])

theorem scaleDepth (h : Generator W u') :
    Num (env W) (fun x ↦ LeafBank.scaleDepth (u' x)) := by
  have v := h.eval _ (Shift.const 0)
  rw [show (fun x ↦ LeafBank.scaleDepth (u' x)) = (fun x ↦
    Nat.clog 2 (((u' x).eval 0).1.natAbs + ((u' x).eval 0).2.natAbs + 1)) by
    funext; rw [LeafBank.scaleDepth]]
  exact clog ((v.re.natAbs.add v.im.natAbs).add (Num.const 1))

theorem squareTo (h : Generator W u') (hn : Num (env W) n) (k : ℕ) :
    Generator W (fun x ↦ LeafBank.repeatSquare (u' x) (min (n x) k)) := by
  induction k with
  | zero => simpa only [Nat.min_zero,LeafBank.repeatSquare] using h
  | succ k ih =>
    have t : Z (env W) (fun x ↦ if n x < k+1 then 1 else 0) :=
      (hn.val.lt (Num.const (k+1)).val).eq (by simp)
    apply (select t ih (ih.mul ih)).eq
    intro x
    by_cases hh : n x < k+1
    · rw [ite_eq_left hh,min_eq_left (by omega : n x ≤ k),min_eq_left hh.le]
    · rw [ite_eq_right hh,min_eq_right (by omega : k ≤ n x),
        min_eq_right (by omega : k+1 ≤ n x),LeafBank.repeatSquare]

theorem square (h : Generator W u') (hn : Num (env W) n) (hk : ∀ x, n x ≤ k) :
    Generator W (fun x ↦ LeafBank.repeatSquare (u' x) (n x)) :=
  (h.squareTo hn k).eq (fun x ↦ by rw [min_eq_left (hk x)])

end Generator
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
