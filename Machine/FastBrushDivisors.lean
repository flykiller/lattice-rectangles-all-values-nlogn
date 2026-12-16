import FastBrushVisit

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
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Harmonic
open Line.ZTransform (load)
variable {I J : α → ℕ} {g m' r b : ℕ}

def address (N i : ℕ) := dest N i%(N+1)

theorem fits (N i : ℕ) : address N i < N+1 := Nat.mod_lt _ (Nat.succ_pos _)
theorem atDest (hi : active N i) : address N i = dest N i :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi.2)

theorem divisors {δ : Type} [AddCommMonoid δ] (hj : 0 < j) (hu : j ≤ N) (f : ℕ → δ) :
    (∑ i ∈ range (budget N), if address N i = j then
      (if active N i ∧ left N i ≤ k then f (left N i) else 0) else 0) =
      ∑ g ∈ Ico 1 (k+1), if g ∣ j then f g else 0 := by
  simp only [← ite_and]
  rw [← sum_filter,← sum_filter]
  refine sum_bij (fun i _ ↦ left N i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    obtain ⟨_,he,ha,hl⟩ := mem_filter.mp hi
    rw [atDest ha] at he
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨leftPos ..,Nat.lt_succ_of_le hl⟩,right N i,he.symm⟩
  · intro i hi l hl he
    obtain ⟨_,hu,ha,_⟩ := mem_filter.mp hi
    obtain ⟨_,hv,hb,_⟩ := mem_filter.mp hl
    have hz := hu.trans hv.symm
    rw [atDest ha,atDest hb,dest,dest,he] at hz
    exact unique ha hb he (Nat.mul_left_cancel (leftPos ..) hz)
  · intro g hg
    obtain ⟨hg',m,he⟩ := mem_filter.mp hg
    obtain ⟨hp,hl⟩ := mem_Ico.mp hg'
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at he;omega)
    obtain ⟨i,hi,ha,hg,hr⟩ := cover hp hm (he ▸ hu : g*m ≤ N)
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,?_,ha,hg ▸ Nat.le_of_lt_succ hl⟩,hg⟩
    rw [atDest ha,dest,hg,hr,← he]

def contribution (N i : ℕ) : VecZ :=
  if active N i ∧ left N i ≤ MainFFT.groups N then load (Third.groups N) (left N i) else 0

def tape := Route.tape (fun N ↦ N+1) budget address contribution

theorem same (hj : 0 < j) (hu : j ≤ N) :
    Canopy.VectorBins.value (budget N) (address N) (contribution N) j =
      load (MainFFT.divideScan N (MainFFT.groups N) (Third.groups N)).data j := by
  rw [(MainFFT.divideSpec ..).2.2 _ hj hu]
  exact divisors hj hu (load (Third.groups N))

end Harmonic
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
