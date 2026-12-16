import FastPrepBufferPair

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

/-- k spare cells are reset when the maximum has been written. -/
structure Fold (e : Codec γ) (u' : γ → ℕ) (k : ℕ) : Prop where
  narrow : ∀ {α : Type} {W : World α} {x : α → γ}, Packed W e x →
    ShortNat W (fun y ↦ u' (x y))
  build : ∀ {α : Type} {W : World α} {x : α → γ}, Packed W e x →
    Writer W (fun y ↦ pad k (u' (x y))) (fun y ↦ (e.pack (x y)).length+1)

theorem scalar (h : ∀ {α : Type} {W : World α} {x : α → γ}, Packed W e x →
    Num W.env (fun y ↦ u' (x y))) : Fold e u' 0 :=
  ⟨fun g ↦ (World.realize (h g).val).narrow,
    fun g ↦ (padded (h g) 0).writer.bound (fun _ _ ↦ Nat.succ_pos _)⟩

theorem Fold.via (h : Fold e u' k) (v : δ → γ) :
    Fold (e.via v) (fun x ↦ u' (v x)) k :=
  ⟨fun {_} {_} {x} g ↦ h.narrow (x := fun y ↦ v (x y)) g,
    fun {_} {_} {x} g ↦ h.build (x := fun y ↦ v (x y)) g⟩

theorem Fold.second (h : Fold e u' k) (d : Codec δ) :
    Fold (d.pair e) (fun x ↦ u' x.2) k := by
  refine ⟨fun g ↦ h.narrow g.split.2,?_⟩
  intro α W x g
  apply (h.build g.split.2).bound
  intro a _
  rw [Codec.pairLength]
  omega

theorem Fold.pair (h : Fold e u' k) (g : Fold d v' l) :
    Fold (e.pair d) (fun x ↦ max (u' x.1) (v' x.2)) (k+(l+1)) := by
  constructor
  · intro α W x a
    obtain ⟨D,s⟩ := h.narrow a.split.1
    obtain ⟨E,t⟩ := g.narrow a.split.2
    refine ⟨D+E,fun y hy ↦ ?_⟩
    dsimp only
    rw [Nat.add_mul]
    rcases le_total (u' (x y).1) (v' (x y).2) with hz|hz
    · rw [max_eq_right hz]
      exact Width.Small.up (t y hy) (Nat.le_add_left _ _)
    · rw [max_eq_left hz]
      exact Width.Small.up (s y hy) (Nat.le_add_right _ _)
  · intro α W x a
    apply (maximum (h.build a.split.1) (g.build a.split.2) (h.narrow a.split.1)
      (g.narrow a.split.2)).rescale 2
    intro y _
    rw [Codec.pairLength]
    omega

end Buffer
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
