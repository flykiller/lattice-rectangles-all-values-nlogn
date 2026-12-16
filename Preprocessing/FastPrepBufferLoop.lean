import FastPrepBufferStep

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

theorem guard (u : γ → ℕ) (s : Packed (X.before n) (e.array deflt) A)
    (l : Room X n (k+3)) : X.CanTest (countOf A) (trace X n u A k) := by
  let d := fun x ↦ countOf A x+1
  let V := X.pull (Sigma.fst : Step d → α)
  let p := fun y : Step d ↦ n y.1
  let j := fun y : Step d ↦ y.2.val
  let r := fun y : Step d ↦ cells k (peak u (A y.1) (j y)) (j y) 0
  have room : Room V p (k+3) := l.pull Sigma.fst
  have hj : ShortNat (V.before p) j :=
    indexSmall s Sigma.fst j (fun y ↦ Nat.le_of_lt_succ y.2.isLt)
  have v : Extends (V.before p) (X.before n) Sigma.fst :=
    advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ rfl)
  have hi : Num (V.after p r).world.env j :=
    room.number (j := 1) (by omega) hj (fun _ ↦ rfl)
  have hw := (room.space r (i := 0) (j := 0) (by omega)).full
  exact World.Codec.testLt hi ((hw.trans ((prior V p r 0).trans v)).number (countNum s))

def elapsed (e : Codec γ) (A : α → Array γ) (x : α) (i : ℕ) :=
  e.offset (A x) i + 3*i

theorem pays (e : Codec γ) (A : α → Array γ) (x : α) (i : ℕ) (hi : i < countOf A x) :
    nextCost e A x i+1+elapsed e A x i ≤ elapsed e A x (i+1) := by
  change i < (A x).size at hi
  rw [nextCost,dite_eq_left hi,elapsed,elapsed,Image.offsetNext e hi]
  omega

theorem total (e : Codec γ) (A : α → Array γ) (x : α) :
    1+(elapsed e A x (countOf A x)+1)+1 ≤ 3*((e.arrayWords (A x)).length+1) := by
  rw [elapsed,countOf,Image.offsetEnd,Codec.arrayLength]
  omega

theorem save (h : Fold e u' k) (s : Packed (X.before n) (e.array deflt) A)
    (l : Room X n (k+3)) :
    X.Saves n (fun x ↦ pad (k+2) (Online.cap u' (A x)))
      (fun x ↦ (e.arrayWords (A x)).length+1) := by
  have init : X.Builds (fun x ↦ trace X n u' A k x 0) (fun _ ↦ 1) := by
    simp only [trace,peakZero,cellsPad]
    apply (padded (Num.const 0) (k+2)).writer.save
    simpa only [padLen] using l
  have iter := loop (X := X.change (fun x ↦ trace X n u' A k x 0))
    (d := countOf A) (S := trace X n u' A k) (cost := nextCost e A) (uses := elapsed e A)
    (fun _ ↦ rfl) (guard u' s l) (step h s l) (fun x _ ↦ pays e A x)
  have hs : X.Builds
      (X.filled n (fun x ↦ cells k (Online.cap u' (A x)) (countOf A x) 0))
      (fun x ↦ 1+(elapsed e A x (countOf A x)+1)) := by
    apply (init.seq iter).eq
    intro x _ i _ _
    simp only [filled,trace,countOf,peakEnd]
  exact (hs.seq (l.reset _ _)).rescale 3 (fun x _ ↦ total e A x)

end Buffer
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
