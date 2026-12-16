import FastPrepPut

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

/-- Logical contents of the region that can be written by preparation.
    Outside its allowed addresses a value is never read. -/
abbrev Image := ℕ → ℤ

structure Frame (α : Type) where
  N : α → ℕ
  space : α → ℕ
  data : α → Image

open Calc
variable {α β : Type} {X : Frame α} {x : α}

namespace Frame

def change (X : Frame α) (v : α → Image) : Frame α := ⟨X.N,X.space,v⟩

def pull (X : Frame α) (q : β → α) : Frame β :=
  ⟨X.N ∘ q,X.space ∘ q,X.data ∘ q⟩

structure Sound (X : Frame α) (x : α) : Prop where
  large : 2^32 ≤ X.N x
  room : divisionSpace (X.N x) ≤ X.space x

structure Matches (X : Frame α) (x : α) (M : Mem w) : Prop where
  input : M 9 = (X.N x:Word w)
  data : ∀ i, base (X.N x) ≤ i → i < X.space x → M i = (X.data x i:Word w)

theorem Matches.keep (hm : X.Matches x M) (hk : 20 ≤ k)
    (h : Keeps (X.N x) k M T) (hn : 2^32 ≤ X.N x) : X.Matches x T := by
  refine ⟨(h 9 le_rfl (Or.inl (by omega))).trans hm.input,?_⟩
  intro i hi hx
  have he := (baseAbove _).trans hi
  exact (h i (by omega) (Or.inr he)).trans (hm.data i hi hx)

def world (X : Frame α) : World α where
  N := X.N
  loaded x m M := X.Sound x ∧ m = X.space x ∧ X.Matches x M
  keep hk h ht := ⟨h.1,h.2.1,h.2.2.keep hk ht h.1.large⟩

theorem input (X : Frame α) : Num X.world.env X.N := by
  have h : X.world.Field (fun _ ↦ 9) (fun x ↦ (X.N x:ℤ)) := by
    refine ⟨⟨1,?_⟩,?_⟩
    · intro x _
      simp only [world,Nat.one_mul]
      exact RegularCount.scalarNat (precisionBound _)
    · intro x m w M hx
      obtain ⟨hs,rfl,hm⟩ := hx
      have hh := hs.room
      have hn := hs.large
      unfold divisionSpace at hh
      exact ⟨by omega,by rw [Int.cast_natCast,hm.input]⟩
  exact h.num (Num.const _)

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
