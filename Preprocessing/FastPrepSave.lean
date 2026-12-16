import FastPrepImage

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

namespace Frame
variable {xs ys : α → List ℤ}

def filled (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) := fun x ↦
  (X.data x).fill (n x) (xs x)

def after (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) := X.change (X.filled n xs)

def Saves (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) (t : α → ℕ) :=
  X.Builds (X.filled n xs) t

theorem scalar (h : X.Address n) (hn : Num X.world.env n) (hf : Z X.world.env f) :
    X.Saves n (fun x ↦ [f x]) (fun _ ↦ 1) :=
  write h hn hf

theorem Saves.append (h : X.Saves n xs t)
    (j : (X.after n xs).Saves (fun x ↦ n x+(xs x).length) ys r) :
    X.Saves n (fun x ↦ xs x ++ ys x) (fun x ↦ t x+r x) := by
  apply Builds.eq (Builds.seq h j)
  intro x _ i _ _
  simp only [after,change,filled,Image.append]

theorem Saves.header (h : X.Saves (fun x ↦ n x+1) xs t)
    (j : (X.after (fun x ↦ n x+1) xs).Saves (fun x ↦ n x+1+(xs x).length) ys r)
    (he : let Y := X.after (fun x ↦ n x+1) (fun x ↦ xs x ++ ys x)
          Y.Address n ∧ Num Y.world.env n ∧ Num Y.world.env (fun x ↦ (xs x).length)) :
    X.Saves n (fun x ↦ World.join (xs x) (ys x)) (fun x ↦ t x+r x+1) := by
  obtain ⟨ha,hb,hc⟩ := he
  apply Builds.eq (Builds.seq (h.append j) (write ha hb hc.val))
  intro x _ i _ _
  simp only [putAt,change,filled,Image.append,Image.header]

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
