import FastReadPlacement
import FastAdaptiveData

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

/-- A common natural bound controls the number of words, all relative
    addresses in the encoding, and the magnitude of signed payloads. -/
structure Enclosed (B : ℕ) (xs : List ℤ) : Prop where
  length : xs.length ≤ B
  cells : ∀ z ∈ xs, z.natAbs ≤ B

namespace Enclosed
variable {xs ys : List ℤ} {z : ℤ}

theorem up (h : Enclosed B xs) (le : B ≤ C) : Enclosed C xs :=
  ⟨h.length.trans le,fun z hz ↦ (h.cells z hz).trans le⟩

theorem single (h : z.natAbs ≤ B) (hb : 1 ≤ B) : Enclosed B [z] := by
  refine ⟨hb,?_⟩
  intro t ht
  simp only [List.mem_singleton] at ht
  exact ht ▸ h

theorem cons (h : Enclosed B xs) (hz : z.natAbs ≤ B+1) : Enclosed (B+1) (z::xs) := by
  refine ⟨Nat.succ_le_succ h.length,?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with he|he
  · exact he ▸ hz
  · exact (h.cells _ he).trans (Nat.le_succ _)

theorem append (h : Enclosed B xs) (t : Enclosed C ys) : Enclosed (B+C) (xs++ys) := by
  refine ⟨?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add h.length t.length
  · intro z hz
    rcases List.mem_append.mp hz with he|he
    · exact (h.cells _ he).trans (Nat.le_add_right _ _)
    · exact (t.cells _ he).trans (Nat.le_add_left _ _)

theorem joined (h : Enclosed B xs) (t : Enclosed C ys) : Enclosed (B+C+1) (join xs ys) := by
  apply (h.append t).cons
  rw [Int.natAbs_natCast]
  exact h.length.trans (by omega)

theorem flat {f : α → List ℤ} {v : List α} (h : ∀ x ∈ v, Enclosed B (f x)) :
    Enclosed (v.length*B) (v.flatMap f) := by
  induction v with
  | nil => exact ⟨by simp,by simp⟩
  | cons x v ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.flatMap_cons]
    exact (h x List.mem_cons_self).append (ih (fun u hu ↦ h u (List.mem_cons_of_mem _ hu)))

theorem width (h : Enclosed (2^L) xs) : ∀ z ∈ xs, Width.Small L z := by
  intro z hz
  have ht := h.cells z hz
  change |z| ≤ 2^L
  rw [← Int.natCast_natAbs]
  exact_mod_cast ht

end Enclosed
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
