import FastCanopySum

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

open Line.ZTransform

/-- Fill samples in frequency order. No list of active pairs is allocated. -/
def scatter (N : ℕ) (f : ℕ → ℕ → VecZ) (r : ℕ) : Array VecZ :=
  r.fold (fun i _ a ↦ a.modify (addr N i) (fun z ↦ z + contribution N f i))
    (Array.replicate (grid N) 0)

def samples (N g : ℕ) (B : Signal.Tables) : Array VecZ :=
  (scatter N (Signal.term N g B) (slots N)).map (shrink (2^Signal.slack N))

theorem scatterSize (N : ℕ) (f : ℕ → ℕ → VecZ) (r : ℕ) : (scatter N f r).size = grid N := by
  induction r with
  | zero => simp [scatter,Nat.fold_zero]
  | succ r ih => simpa only [scatter,Nat.fold_succ,Array.size_modify] using ih

theorem scatterValue (N : ℕ) (f : ℕ → ℕ → VecZ) (r u : ℕ) (hu : u < (scatter N f r).size) :
    (scatter N f r)[u] = ∑ i ∈ range r, if addr N i = u then contribution N f i else 0 := by
  induction r with
  | zero => simp [scatter,Nat.fold_zero]
  | succ r ih =>
    have he : scatter N f (r+1) =
        (scatter N f r).modify (addr N r) (fun z ↦ z + contribution N f r) := by
      simp only [scatter,Nat.fold_succ]
    simp only [he,Array.getElem_modify,sum_range_succ,ih]
    split <;> simp

theorem scatterEq (hn : 2 ≤ N) (g : ℕ) (B : Signal.Tables) :
    samples N g B = Signal.samples N g B := by
  have he : (Signal.samples N g B).size = grid N := (Signal.follows N g B _).2.2.2
  apply Array.ext (by rw [he,samples,Array.size_map,scatterSize])
  intro u hu hv
  have hx := sampleEq hn g B (u := u) (by rwa [← he])
  rw [load,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hv,Option.getD_some] at hx
  simp only [samples,Array.getElem_map,scatterValue,hx]
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
