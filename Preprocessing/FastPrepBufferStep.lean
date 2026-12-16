import FastPrepBufferMerge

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

namespace Buffer
variable {zs : α → List ℤ} {b : α → ℕ} {l : ℕ}

variable {b' : α → ℕ} {u' : γ → ℕ} {v' : δ → ℕ}

variable {c' : α → ℕ}

def trace (X : Frame α) (n : α → ℕ) (u : γ → ℕ) (A : α → Array γ) (k : ℕ)
    (x : α) (i : ℕ) := (X.data x).fill (n x) (cells k (peak u (A x) i) i 0)

def nextCost (e : Codec γ) (A : α → Array γ) (x : α) (i : ℕ) : ℕ :=
  if hi : i < (A x).size then (e.pack (A x)[i]).length+2 else 0

theorem countNum (s : Packed W (e.array deflt) A) : Num W.env (countOf A) := by
  obtain ⟨_,g⟩ := s
  exact Codec.arraySize (d := e) (v := A) g

theorem indexSmall (s : Packed W (e.array deflt) A)
    (q : β → α) (i : β → ℕ) (hi : ∀ y, i y ≤ countOf A (q y)) :
    ShortNat (W.pull q) i := by
  obtain ⟨D,g⟩ := (World.realize (countNum s).val).narrow
  exact ⟨D,fun y hy ↦ World.smallNatLe (g (q y) hy) (hi y)⟩

theorem step (h : Fold e u' k) (s : Packed (X.before n) (e.array deflt) A)
    (l : Room X n (k+3)) :
    (X.stage (countOf A) (trace X n u' A k)).Builds
      (nextImage (countOf A) (trace X n u' A k)) (prices (countOf A) (nextCost e A)) := by
  let V := X.pull (Sigma.fst : Item A → α)
  let p := fun y : Item A ↦ n y.1
  let j := fun y : Item A ↦ y.2.val
  let a := fun y : Item A ↦ peak u' (A y.1) (j y)
  let z := fun y : Item A ↦ u' (item A y)
  let r := fun y : Item A ↦ cells k (a y) (j y) 0
  have room : Room V p (k+3) := l.pull Sigma.fst
  have hj : ShortNat (V.before p) j :=
    indexSmall s Sigma.fst j (fun y ↦ y.2.isLt.le)
  have ha : ShortNat (V.before p) a := h.narrowPeak s Sigma.fst j
  have v : Extends (V.before p) (X.before n) Sigma.fst :=
    advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ rfl)
  let U := part V p r 2
  have hi : Num U.env j := room.beforeNumber (j := 1) (by decide : 1 < 2) hj (fun _ ↦ rfl)
  have val : Packed U e (item A) :=
    (s.extend ((prior V p r 2).trans v)).get hi (fun y ↦ y.2.isLt)
  have read : (V.after p r).Builds (V.filled p (fun y ↦ cells k (a y) (j y) (z y)))
      (fun y ↦ (e.pack (item A y)).length + 1) :=
    room.tail (i := 2) (j := k+1) (xs := fun y ↦ [(a y:ℤ),(j y:ℤ)])
      (ys := fun _ ↦ pad k 0) (zs := fun y ↦ pad k (z y)) (by omega)
      (fun _ ↦ rfl) (fun _ ↦ padLen ..) (fun _ ↦ padLen ..) (h.build val)
  refine ((read.seq (room.merge ha hj (c' := z) (h.narrow (W := U) val))).bound ?_).eq ?_
  · intro y _
    simp only [prices,nextCost,dite_eq_left (show y.2.val < (A y.1).size from y.2.isLt)]
    exact le_rfl
  · intro y _ i _ _
    change _ = (X.data y.1).fill (n y.1)
      (cells k (peak u' (A y.1) (y.2.val+1)) (y.2.val+1) 0) i
    rw [peakNext u' y.2.isLt]
    rfl

end Buffer
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
