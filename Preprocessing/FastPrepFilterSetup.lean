import FastPrepFilterState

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


namespace Pages
open Line.Build Cells.Setup.Frame
variable {δ : Type} {e : Codec γ} {y₀ : γ} {a' b' i' j' : α → ℕ}
variable {z : α → Build.Shape} {k' : α → Key} {u' : α → VecZ}
variable {b K L H M' : ℕ}

namespace Ranks
variable {xs : List VecZ} {pick : VecZ → Bool}
variable {src : α → List VecZ} {keep : α → VecZ → Bool}

variable {map' : β → α} {idx : β → ℕ}

def steps (src : α → List VecZ) (x : α) := (src x).length
def out (src : α → List VecZ) (keep : α → VecZ → Bool) (x : α) :=
  kept (keep x) (src x)

def state (X : Frame α) (n : α → ℕ) (src : α → List VecZ) (keep : α → VecZ → Bool) :=
  fun x ↦ cursor (X.data x) (n x) (keep x) (src x)

def loopFrame (X : Frame α) (n : α → ℕ) (src : α → List VecZ) (keep : α → VecZ → Bool)
    (q : β → α) (i : β → ℕ) :=
  (X.pull q).change (fun y ↦ state X n src keep (q y) (i y))

def nextFrame (X : Frame α) (n : α → ℕ) (src : α → List VecZ) (keep : α → VecZ → Bool)
    (q : β → α) (i : β → ℕ) :=
  (X.pull q).change (fun y ↦ linked (X.data (q y)) (n (q y)) (keep (q y)) (src (q y)) (i y))

def doneFrame (X : Frame α) (n : α → ℕ) (src : α → List VecZ) (keep : α → VecZ → Bool)
    (q : β → α) (i : β → ℕ) :=
  (X.pull q).change (fun y ↦ added (X.data (q y)) (n (q y)) (keep (q y)) (src (q y)) (i y))

def loc (n : α → ℕ) (src : α → List VecZ) (keep : α → VecZ → Bool) (q : β → α)
    (i : β → ℕ) :=
  fun y ↦ place (n (q y)) (keep (q y)) (src (q y)) (i y)

theorem prior (V : Image) (hi : i < k) (p : VecZ → Bool) (xs : List VecZ) (j : ℕ) :
    cursor V k p xs j i = V i := by
  rw [cursor,Function.update_of_ne hi.ne,Image.arrayState,Function.update_of_ne hi.ne,
    Image.outside _ _ _ (by omega),Image.outside _ _ _ (by omega)]

theorem priorLink (V : Image) (hi : i < k) (p : VecZ → Bool) (xs : List VecZ) (j : ℕ) :
    linked V k p xs j i = V i := by
  rw [linked,linkAt,Function.update_of_ne (by omega : i ≠ k+1+rank p xs j),prior _ hi]

theorem priorDone (V : Image) (hi : i < k) (p : VecZ → Bool) (xs : List VecZ) (j : ℕ) :
    added V k p xs j i = V i := by
  rw [added,Image.outside _ _ _ (Or.inl (by unfold place; omega)),priorLink _ hi]

structure Pass (X : Frame α) (n : α → ℕ) (src : α → List VecZ)
    (keep : α → VecZ → Bool) : Prop where
  plan : X.Plan n Codec.vec (out src keep)
  input : Index (X.before n) src keep

namespace Pass
variable (h : Pass X n src keep)
include h

theorem initial (q : β → α) (i : β → ℕ) :
    Extends (loopFrame X n src keep q i).world (X.before n) q :=
  h.plan.prior (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ hi ↦ prior _ hi _ _ _)

theorem final (q : β → α) (i : β → ℕ) :
    Extends (doneFrame X n src keep q i).world (X.before n) q :=
  h.plan.prior (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ hi ↦ priorDone _ hi _ _ _)

omit h in
theorem writing (X : Frame α) (n : α → ℕ) (src : α → List VecZ) (keep : α → VecZ → Bool)
    (q : β → α) (i : β → ℕ) :
    Extends ((nextFrame X n src keep q i).before (loc n src keep q i)) (X.before n) q :=
  advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ by unfold loc place; omega)
    (fun _ _ _ hi ↦ priorLink _ hi _ _ _)

end Pass
end Ranks
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
