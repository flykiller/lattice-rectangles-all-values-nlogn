import FastPrepBufferPeak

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

def cells (k a i z : ℕ) : List ℤ := (a:ℤ) :: (i:ℤ) :: pad k z

theorem cellsLength (k a i z : ℕ) : (cells k a i z).length = k+3 := by
  simp only [cells,List.length_cons,padLen]

theorem cellsPad (k a : ℕ) : cells k a 0 0 = pad (k+2) a := by
  simp only [cells,pad,Nat.cast_zero,List.replicate_succ]

variable (h : Room X n (k+3))
include h

theorem Room.merge (ha : ShortNat (X.before n) b)
    (hi : ShortNat (X.before n) b') (hz : ShortNat (X.before n) c') :
    (X.after n (fun x ↦ cells k (b x) (b' x) (c' x))).Builds
      (X.filled n (fun x ↦ cells k (max (b x) (c' x)) (b' x+1) 0)) (fun _ ↦ 1) := by
  let src := fun x ↦ cells k (b x) (b' x) (c' x)
  let a := fun x ↦ max (b x) (c' x)
  have f₁ : Num (X.after n src).world.env b :=
    h.number (j := 0) (by omega) ha (fun _ ↦ rfl)
  have f₂ : Num (X.after n src).world.env c' :=
    h.number (j := 2) (by omega) hz (fun _ ↦ rfl)
  have upd : (X.after n src).Builds (X.filled n (fun x ↦ cells k (a x) (b' x) (c' x)))
      (fun _ ↦ 1) :=
    h.first (by omega) (f₁.max f₂).val
  have f₃ : Num (X.after n (fun x ↦ cells k (a x) (b' x) (c' x))).world.env b' :=
    h.number (j := 1) (by omega) hi (fun _ ↦ rfl)
  have inc : (X.after n (fun x ↦ cells k (a x) (b' x) (c' x))).Builds
      (X.filled n (fun x ↦ cells k (a x) (b' x+1) (c' x))) (fun _ ↦ 1) :=
    h.second (by omega) (f₃.add (Num.const 1)).val
  apply (upd.next inc).next
  exact h.third (by omega) (Num.const 0).val

theorem Room.reset (b b' : α → ℕ) :
    (X.after n (fun x ↦ cells k (b x) (b' x) 0)).Builds
      (X.filled n (fun x ↦ pad (k+2) (b x))) (fun _ ↦ 1) := by
  simp only [← cellsPad]
  exact h.second (by omega) (Num.const 0).val

end Buffer
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
