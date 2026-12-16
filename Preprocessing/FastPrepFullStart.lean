import FastPrepRelocateContract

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


namespace Full
open Cells.Setup.Frame Directory
attribute [local irreducible] Relocate.limit Directory.words

structure Input where
  N : ℕ
  space : ℕ
  data : Image
  room : Relocate.limit N ≤ space

def beginFrame : Frame Input := ⟨Input.N,Input.space,Input.data⟩

def takeInput (hm : Relocate.limit N ≤ m) (M : Mem w) : Input :=
  ⟨N,m,fun i ↦ ((M i).val:ℤ),hm⟩

theorem low (N : ℕ) : divisionSpace N ≤ Relocate.limit N :=
  (show divisionSpace N ≤ extent N from Nat.le_add_right _ _).trans (Relocate.finalRoom N)

theorem sound (hn : 2^32 ≤ N) (hm : Relocate.limit N ≤ m) (M : Mem w) :
    beginFrame.Sound (takeInput hm M) := ⟨hn,(low N).trans hm⟩

theorem matchesInput (hm : Relocate.limit N ≤ m) (h : Blank N M) :
    beginFrame.Matches (takeInput hm M) M := by
  refine ⟨h.1,?_⟩
  intro i _ _
  change M i = (((M i).val:ℤ):Word w)
  rw [Int.cast_natCast,castVal]

theorem room : Relocate.Room beginFrame.rooted := fun x _ ↦ x.room

noncomputable def delivered := Relocate.image beginFrame.rooted

theorem rootBudget (X : Frame α) :
    X.Builds X.rooted.data (fun x ↦ (X.N x+1)*precision (X.N x)) := by
  apply X.findRoot.rescale 2
  intro x _
  apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (precisionPos _)))
  change 2*(X.N x).sqrt+1 ≤ 2*(X.N x+1)
  have := Nat.sqrt_le_self (X.N x)
  omega

theorem complete :
    beginFrame.Builds delivered.data (fun x ↦ (x.N+1)*precision x.N) ∧ delivered.Installed := by
  obtain ⟨b,h⟩ := room.build beginFrame.rootSaved
  refine ⟨(rootBudget _).next (b.bound ?_),h⟩
  exact fun _ _ ↦ Nat.mul_le_mul_right _ (Nat.le_succ _)

end Full
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
