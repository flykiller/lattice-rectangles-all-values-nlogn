import FastPrepOrderWrite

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

variable {s : Build.Shape} {u : VecZ} {flip slope : Bool}
open Sorting

theorem compact {A : Array γ} (h : ∀ x ∈ A, Enclosed K (e.pack x)) :
    Enclosed (arrLen A.size K) (e.arrayWords A) := by
  have ht := Enclosed.content h
  have hu := Enclosed.index h
  apply Enclosed.cons _ (by rw [Int.natAbs_natCast]; omega)
  constructor
  · rw [List.length_append,Codec.offsetsLength]
    exact Nat.add_le_add_left ht.length _
  · intro z hz
    rcases List.mem_append.mp hz with g|g
    · exact hu.cells _ g
    · exact (ht.cells _ g).trans (Nat.le_add_left _ _)

theorem compactTab {f : Fin k → γ} (h : ∀ i, Enclosed K (e.pack (f i))) :
    Enclosed (arrTime k K) (e.arrayWords (Array.ofFn f)) := by
  have ht : ∀ x ∈ Array.ofFn f, Enclosed K (e.pack x) := by
    intro x hx
    obtain ⟨i,rfl⟩ := Array.mem_ofFn.mp hx
    exact h i
  exact (compact ht).up (by rw [Array.size_ofFn]; exact sizeLeTime ..)

theorem compactAxis {f : ℤ → γ} (h : ∀ i ∈ axisZ a, Enclosed K (e.pack (f i))) :
    Enclosed (arrTime (axisCount a) K) (e.arrayWords (axisStore a f)) := by
  apply compactTab
  intro i
  apply h
  rw [axisZ,Finset.mem_Icc]
  omega

theorem compactOrders {f : VecZ → Bool → γ} (y₀ : γ)
    (h : ∀ d ∈ directions a b, ∀ p, Enclosed K (e.pack (f d p))) :
    Enclosed (orderTime a b K) (((e.pair e).plane (y₀,y₀)).pack (orders a b f)) := by
  apply compactTab (e := (e.pair e).array (y₀,y₀))
  intro i
  apply compactAxis (e := e.pair e)
  intro j hj
  have hx : ((i.val:ℤ)+1,j) ∈ directions a b := by
    rw [axisZ,Finset.mem_Icc] at hj
    simp only [directions,Finset.mem_product,Finset.mem_Icc]
    omega
  exact (h _ hx false).joined (h _ hx true)

theorem compactStore {f : Build.Shape → γ}
    (h : ∀ s ∈ shapeCodes N, Enclosed K (e.pack (f s)))
    (hem : Enclosed K (e.pack y₀)) :
    Enclosed (shapeTime N K) ((e.plane y₀).pack (store N y₀ f)) := by
  apply compactTab (e := e.array y₀)
  intro i
  apply compactTab (e := e)
  intro j
  apply Enclosed.up _ (Nat.le_succ K)
  unfold slot
  split
  · exact h _ (member i.isLt j.isLt (by assumption))
  · exact hem

end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
