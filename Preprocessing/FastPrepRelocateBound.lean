import FastPrepRelocateSlots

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


namespace Relocate
open Cells.Setup.Frame Directory Assembly

theorem footprint : ∃ K : ℕ, ∀ N, 2^32 ≤ N → limit N ≤ K*N := by
  obtain ⟨K,g⟩ := wholeBound.memory
  refine ⟨4+K,fun N hn ↦ ?_⟩
  rw [limit,divisionSpace,Nat.add_mul]
  have h := g N hn
  omega

theorem Saved.readNum {u : ℕ → ℕ} (h : Saved X j u) (hj : j < 2^31)
    (hu : ∀ N, u N ≤ limit N) : Num X.world.env (fun x ↦ u (X.N x)) := by
  obtain ⟨K,g⟩ := footprint
  obtain ⟨D,s⟩ := (World.realize ((Num.const K).mul X.input).val).narrow
  apply Frame.read (X.slotRoom hj) (X.slotNum j) _ h
  exact ⟨D,fun x hx ↦ World.smallNatLe (s x hx) ((hu _).trans (g _ hx))⟩

theorem Pointers.length (h : Pointers X) : Num X.world.env (fun x ↦ width (X.N x)) :=
  h.len.readNum (by decide) (fun N ↦ (Nat.le_add_left _ _).trans (limitEq N).le)

theorem Pointers.start (h : Pointers X) : Num X.world.env (fun x ↦ fromAddr (X.N x)) :=
  h.src.readNum (by decide) (fun N ↦ (Nat.le_add_right _ _).trans (limitEq N).le)

noncomputable def contents (X : Frame α) (x : α) (i : ℕ) :=
  (X.data x).fill (divisionSpace (X.N x)) ((words (X.N x)).take i)

theorem belowData (X : Frame α) (hx : X.Sound x) (hi : 1 ≤ i) (hj : i ≤ 2) (k l : ℕ) :
    X.indexed 0 (fun x i ↦ contents X x (i+l)) x k (X.slot i x) = X.data x (X.slot i x) := by
  have he : X.slot i x ≠ X.slot 0 x := by unfold Frame.slot; omega
  rw [indexed,Function.update_of_ne he,contents,Frame.slot,Image.outside _ _ _ (Or.inl (gap hx.large hj))]

theorem Pointers.stage (h : Pointers X) (d : α → ℕ) (l : ℕ) :
    Pointers (X.running 0 d (fun x i ↦ contents X x (i+l))) := by
  constructor
  · intro y hy
    have t : X.Sound y.1 := ⟨hy.large,hy.room⟩
    exact (belowData X t le_rfl (by decide) y.2.val l).trans (h.src y.1 t)
  · intro y hy
    have t : X.Sound y.1 := ⟨hy.large,hy.room⟩
    exact (belowData X t (by decide) le_rfl y.2.val l).trans (h.len y.1 t)

end Relocate
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
