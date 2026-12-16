import FastPrepBufferTail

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

def ShortNat (W : World α) (b : α → ℕ) := W.Narrow (fun x ↦ (b x : ℤ))

theorem padMore (k l b : ℕ) :
    pad k b ++ List.replicate (l+1) 0 = pad (k + (l+1)) b := by
  simp only [pad,List.cons_append,List.replicate_add]

theorem Room.maximum (h : Room X n (k+(l+1)+1))
    (hf : ShortNat (X.before n) b) (hg : ShortNat (X.before n) b') :
    (X.after n (fun x ↦ pad k (b x) ++ pad l (b' x))).Builds
      (X.filled n (fun x ↦ pad (k+(l+1)) (max (b x) (b' x)))) (fun _ ↦ 1) := by
  let src := fun x ↦ pad k (b x) ++ pad l (b' x)
  have f₁ : Num (X.after n src).world.env b :=
    h.number (j := 0) (by omega) hf (fun _ ↦ rfl)
  have f₂ : Num (X.after n src).world.env b' := by
    apply h.number (j := k+1) (by omega) hg
    intro x
    unfold src
    rw [List.getElem?_append_right (by rw [padLen]),padLen,Nat.sub_self]
    rfl
  have g : (X.after n src).Builds
      (X.filled n (fun x ↦ pad k (max (b x) (b' x)) ++ pad l (b' x))) (fun _ ↦ 1) :=
    h.edit (i := 0) (by omega) (f₁.max f₂).val (fun _ ↦ replaceFirst ..)
  apply g.next
  have a := h.tail (i := k+1) (j := l+1) (xs := fun x ↦ pad k (max (b x) (b' x)))
    (ys := fun x ↦ pad l (b' x)) (zs := fun _ ↦ List.replicate (l+1) 0)
    (by omega) (fun _ ↦ padLen ..) (fun _ ↦ padLen ..)
    (fun _ ↦ List.length_replicate) (zeros _ _).writer
  simp only [padMore] at a
  exact a

theorem maximum (h : Writer W (fun x ↦ pad k (b x)) t)
    (g : Writer W (fun x ↦ pad l (b' x)) r) (hf : ShortNat W b) (hg : ShortNat W b') :
    Writer W (fun x ↦ pad (k+(l+1)) (max (b x) (b' x))) (fun x ↦ t x+r x+1) := by
  refine ⟨(Num.const _).eq (fun _ ↦ (padLen ..).symm),?_⟩
  intro β Y q p v loc
  have ll : Room Y p (k+(l+1)+1) := by simpa only [padLen] using loc
  apply Builds.seq ((h.append g).put v _)
  · exact ll.maximum (v.narrow hf) (v.narrow hg)
  · refine ⟨ll.low,?_,ll.start⟩
    intro y hy
    rw [List.length_append,padLen,padLen,show k+1+(l+1) = k+(l+1)+1 by omega]
    exact ll.high _ hy

end Buffer
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
