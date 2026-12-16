import FastPrepLiftRules

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 195000
attribute [local irreducible] Level.prepare Level.slots Level.width Transfer.rep
  Direction.store Direction.table

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Lift
open Cells.Setup.Frame Transfer
variable {d D u₀ b l z : ℕ} {u' d' e' i' j' s' m' l' r' : α → ℕ}

variable {ι : Type} {E : α → ι → ℤ}
variable {v' z' : α → VecZ} {A : α → NodesZ} {b' : α → ℕ}

variable {w' p' : Bool} {C' : α → ChildZ} {T' : α → Level.BankZ}

theorem reuse (g : Cubes.Grid W) (hu : Num W.env u') (hd : Num W.env d') (T : α → Level.BankZ) :
    Calc.Flag W.env (fun x ↦ (Level.choose (W.N x) (u' x) (d' x) (T x)).isSome) := by
  have a := Charts.localNum g hu
  have b := Charts.localNum g hd
  have h := Route.same (b.mod a) (Num.const 0)
  have t := Route.le ((Num.const 40).mul a) b
  unfold Route.Test at h t
  apply (h.mul t).eq
  intro x
  simp only [Level.choose,Nat.dvd_iff_mod_eq_zero]
  split <;> rename_i hh <;> simp [hh]

theorem bottom (W : World α) :
    Rules W (fun x ↦ Level.width (W.N x) 2) (fun x ↦ Level.width (W.N x) 2) (fun _ ↦ none) :=
  ⟨Z.const 0,fun _ h ↦ (by cases h),fun _ _ ↦ lowCount _⟩

theorem upper (g : Cubes.Grid W) (hu : Num W.env u') (hd : Num W.env d') (T : α → Level.BankZ)
    (hc : ∀ x, ¬ reuseAt (W.N x) (u' x) (d' x) →
      localSize (W.N x) (d' x) ≤ 327680*Short.width (W.N x)) :
    Rules W d' u' (fun x ↦ Level.choose (W.N x) (u' x) (d' x) (T x)) := by
  refine ⟨reuse g hu hd T,?_,?_⟩
  · intro x
    unfold Level.choose
    split
    · exact fun _ ↦ ⟨_,rfl⟩
    · exact fun h ↦ by cases h
  · intro x
    unfold Level.choose
    split
    · exact fun h ↦ by cases h
    · rename_i h
      exact fun _ ↦ countBound (hc x h)

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
