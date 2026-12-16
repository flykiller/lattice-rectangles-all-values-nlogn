import FastPrepSortTags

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


namespace Sorting
open Line.Build
variable {slope flip : Bool}

variable {ι : Type} {E : α → ι → ℤ} {tasks : α → Job} {J : Job} {x₀ y₀ : α → VecZ}
variable {c₁ c₂ : α → Bool} {idx best prev : α → ℕ}

namespace Job

theorem entryOrder (hi : i < J.len slope) (hj : j < J.len slope)
    (flip : Bool) : J.before slope flip (J.entry slope flip i) (J.entry slope flip j) ↔ i ≤ j := by
  have ht := List.pairwise_mergeSort (List.zipIdxLE_trans (J.trans slope flip))
    (List.zipIdxLE_total (J.total slope flip)) (J.src slope).zipIdx
  have hl : ∀ a b, ∀ h₁ : a < (J.tagged slope flip).length,
      ∀ h₂ : b < (J.tagged slope flip).length, a < b →
      J.before slope flip (J.entry slope flip a) (J.entry slope flip b) = true := by
    intro a b h₁ h₂ hab
    have hu := List.pairwise_iff_getElem.mp ht a b h₁ h₂ hab
    change List.zipIdxLE _ (J.tagged slope flip)[a] (J.tagged slope flip)[b] = true at hu
    rw [hasTag h₁,hasTag h₂] at hu
    exact hu
  rw [← taggedLen J slope flip] at hi hj
  constructor
  · intro h
    by_contra! hji
    have he := Job.antisymm h (hl _ _ hj hi hji)
    have hh : (J.tagged slope flip)[i] = (J.tagged slope flip)[j] := by
      rw [hasTag hi,hasTag hj,he]
    exact hji.ne' ((J.unique slope flip).getElem_inj_iff.mp hh)
  · intro h
    rcases h.eq_or_lt with rfl|h
    · exact Job.refl _ _ _ _
    · exact hl _ _ hi hj h

def allowed (J : Job) (slope flip : Bool) (prev i : ℕ) :=
  decide (prev = J.len slope) || !(J.before slope flip i prev)

def prior (J : Job) (slope flip : Bool) : ℕ → ℕ
  | 0 => J.len slope
  | i+1 => J.entry slope flip i

theorem afterPrior (hi : i < J.len slope) (hj : j < J.len slope) (flip : Bool) :
    J.allowed slope flip (J.prior slope flip i) (J.entry slope flip j) ↔ i ≤ j := by
  cases i with
  | zero => simp [prior,allowed]
  | succ i =>
    have h := Nat.lt_of_succ_lt hi
    simp only [prior,allowed,Bool.or_eq_true,decide_eq_true_eq,(entryLt h flip).ne,
      false_or,← Bool.not_eq_true,Bool.not_eq_true']
    rw [entryOrder hj h]
    omega

theorem min (hi : i < J.len slope) (flip : Bool) :
    J.allowed slope flip (J.prior slope flip i) (J.entry slope flip i) = true ∧
    ∀ j < J.len slope, J.allowed slope flip (J.prior slope flip i) j →
      J.before slope flip (J.entry slope flip i) j = true := by
  refine ⟨(afterPrior hi hi flip).mpr le_rfl,?_⟩
  intro j hj
  obtain ⟨t,ht,rfl⟩ := entryOnto hj flip
  exact fun h ↦ (entryOrder hi ht flip).mpr ((afterPrior hi ht flip).mp h)

end Job
end Sorting
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
