import FastPrepOrderRows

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

theorem flatLength {l : List γ} (h : ∀ y ∈ l, (e.pack y).length ≤ K) :
    (l.flatMap e.pack).length ≤ l.length*K := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)))
      (h x List.mem_cons_self)

theorem tabSize {f : Fin k → γ} (h : ∀ i, (e.pack (f i)).length ≤ K) :
    (e.arrayWords (Array.ofFn f)).length ≤ arrLen k K := by
  have hh : ∀ y ∈ (Array.ofFn f).toList, (e.pack y).length ≤ K := by
    intro y hy
    simp only [Array.toList_ofFn,List.mem_ofFn] at hy
    obtain ⟨i,rfl⟩ := hy
    exact h i
  have ht := flatLength hh
  conv at ht => rhs; rw [Array.length_toList,Array.size_ofFn]
  rw [Codec.arrayLength,Array.size_ofFn,arrLen]
  exact Nat.succ_le_succ (Nat.add_le_add_left ht _)

theorem axisSize {f : ℤ → γ} (h : ∀ i ∈ axisZ a, (e.pack (f i)).length ≤ K) :
    (e.arrayWords (axisStore a f)).length ≤ arrLen (axisCount a) K := by
  apply tabSize
  intro i
  apply h
  rw [axisZ,Finset.mem_Icc]
  omega

theorem orderLength {f : VecZ → Bool → γ} (y₀ : γ)
    (h : ∀ d ∈ directions a b, ∀ p, (e.pack (f d p)).length ≤ K) :
    (((e.pair e).plane (y₀,y₀)).pack (orders a b f)).length ≤ orderSize a b K := by
  unfold orderSize orders
  apply tabSize (e := (e.pair e).array (y₀,y₀))
  intro i
  apply axisSize (e := e.pair e)
  intro j hj
  have hx : ((i.val:ℤ)+1,j) ∈ directions a b := by
    rw [axisZ,Finset.mem_Icc] at hj
    simp only [directions,Finset.mem_product,Finset.mem_Icc]
    omega
  rw [Codec.pairLength]
  exact Nat.succ_le_succ (Nat.add_le_add (h _ hx false) (h _ hx true))

theorem sizeLeTime (a t : ℕ) : arrLen a t ≤ arrTime a t := by
  rw [arrLen,arrTime,Nat.add_mul,Nat.mul_comm t]
  omega

theorem timeMono (h : a ≤ b) (g : K ≤ L) : arrTime a K ≤ arrTime b L :=
  Nat.succ_le_succ (Nat.mul_le_mul (Nat.add_le_add_right g _) h)

theorem sizeMono (h : a ≤ b) (g : K ≤ L) : arrLen a K ≤ arrLen b L :=
  Nat.succ_le_succ (Nat.add_le_add h (Nat.mul_le_mul h g))

theorem orderBoth (a b t : ℕ) : orderSize a b t ≤ orderTime a b t :=
  (sizeLeTime ..).trans (timeMono le_rfl (sizeLeTime ..))

theorem orderRate (a b t : ℕ) :
    orderTime a b t ≤ 3*(t+t+9)*((a+1)*(b+1)) := by
  have ha : 0 < axisCount (a+1) := Nat.succ_pos _
  have hb : axisCount (a+1) ≤ 3*(a+1) := Leaves.axisBound (Nat.succ_pos _)
  have ht := Cubes.timeStep ha (Nat.succ_pos 0) (Nat.le_refl ((t+t+1)*1))
  rw [Nat.mul_one,Nat.mul_one] at ht
  refine (Cubes.timeStep (Nat.succ_pos b) ha ht).trans ?_
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (b+1) hb)).trans_eq (by ring)
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
