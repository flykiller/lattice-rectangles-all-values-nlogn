import FastPrepOrderCost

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

def limit (N : ℕ) := 192*Line.rad N^2

def admitted (N : ℕ) (s : Build.Shape) := (2^s.1+1)*(2^s.2+1) ≤ limit N

instance (N : ℕ) (s : Build.Shape) : Decidable (admitted N s) := by
  unfold admitted
  infer_instance

def slot (N : ℕ) (y₀ : γ) (f : Build.Shape → γ) (s : Build.Shape) :=
  if admitted N s then f s else y₀

def store (N : ℕ) (y₀ : γ) (f : Build.Shape → γ) :=
  Array.ofFn fun i : Fin (dimCount N) ↦ Array.ofFn fun j : Fin (dimCount N) ↦
    slot N y₀ f (i.val,j.val)

def shapeTime (N t : ℕ) := arrTime (dimCount N) (arrTime (dimCount N) (t+1))

theorem member (hi : i < dimCount N) (hj : j < dimCount N) (h : admitted N (i,j)) :
    (i,j) ∈ shapeCodes N := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,
    Finset.mem_range.mpr hj⟩,?_⟩
  rw [gridCard]
  exact h

theorem limitAt (hn : Num W.env W.N) : Num W.env (fun x ↦ limit (W.N x)) :=
  (Num.const 192).mul ((Scale.radius hn).pow 2)

theorem dimAt (hn : Num W.env W.N) : Num W.env (fun x ↦ dimCount (W.N x)) :=
  (Num.const 9).add ((Num.const 2).mul (((Scale.precisionAt hn).add
    (Num.const 9)).div (Num.const 10)))

theorem powerAt (hi : Num W.env i') (ht : ∀ x, i' x < dimCount (W.N x)) :
    Num W.env (fun x ↦ 2^i' x) := by
  apply Scale.shift hi
  refine ⟨11,?_⟩
  intro x _
  have g := ht x
  have p := precisionPos (W.N x)
  unfold dimCount at g
  omega

structure Grid (W : World α) (z : α → Build.Shape) : Prop where
  input : Num W.env W.N
  x : Num W.env (fun y ↦ (z y).1)
  y : Num W.env (fun y ↦ (z y).2)
  a : Num W.env (fun y ↦ 2^(z y).1)
  b : Num W.env (fun y ↦ 2^(z y).2)
  good : ∀ y, z y ∈ shapeCodes (W.N y)

theorem Grid.extend (h : Grid W z) (v : Extends U W q) : Grid U (fun y ↦ z (q y)) :=
  ⟨(v.number h.input).eq (fun _ ↦ (v.size _).symm),v.number h.x,v.number h.y,v.number h.a,
    v.number h.b,fun y ↦ by rw [v.size]; exact h.good _⟩

theorem Grid.allowed (h : Grid W z) (x : α) : admitted (W.N x) (z x) := by
  have g := (Finset.mem_filter.mp (h.good x)).2
  rw [gridCard] at g
  exact g

end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
