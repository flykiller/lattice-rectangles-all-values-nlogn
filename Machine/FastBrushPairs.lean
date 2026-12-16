import FastBrushTail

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
namespace Third
open Line.ZTransform (load)
variable {I J R : α → ℕ}

def count (N : ℕ) := side N*side N
def pair (N i : ℕ) : Rectangles.Pair := (i/side N,i%side N)
def ok (N i : ℕ) := 0 < (pair N i).2 ∧ (pair N i).2 < (pair N i).1
instance (N i : ℕ) : Decidable (ok N i) := by unfold ok;infer_instance
def bucket (N i : ℕ) : ℕ := poleGcd (pair N i)

theorem countBound (N : ℕ) : count N ≤ 4*N := by
  have he : count N = 2*visits N := by unfold count visits side;ring
  rw [he]
  have := visitBound N
  omega

theorem limits (hn : 2^32 ≤ N) (hi : i < count N) :
    (pair N i).1 < side N ∧ (pair N i).2 < side N :=
  ⟨(Nat.div_lt_iff_lt_mul (pos hn)).mpr hi,Nat.mod_lt _ (pos hn)⟩

theorem located (hn : 2^32 ≤ N) (hi : i < count N) : bucket N i < side N := by
  obtain ⟨ha,hb⟩ := limits hn hi
  unfold bucket poleGcd
  by_cases he : (pair N i).1 = 0
  · rwa [he,zero_add,Nat.gcd_zero_left]
  exact lt_of_le_of_lt (Nat.gcd_le_left _ (Nat.pos_of_ne_zero he)) ha

theorem reindex {δ : Type} [AddCommMonoid δ] (hn : 2^32 ≤ N) (f : Rectangles.Pair → δ) :
    (∑ i ∈ range (count N), if ok N i then f (pair N i) else 0) =
      ∑ z ∈ Poles.directions N.sqrt, f z := by
  rw [← sum_filter]
  refine sum_bij (fun i _ ↦ pair N i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    obtain ⟨hu,ho⟩ := mem_filter.mp hi
    rw [Poles.directions,List.mem_toFinset,Rectangles.memPairs]
    have ha := (limits hn (mem_range.mp hu)).1
    exact ⟨ho.1,ho.2,Nat.le_sub_one_of_lt ha⟩
  · intro i _ j _ he
    have hu : ∀ i, side N*(pair N i).1+(pair N i).2=i := fun i ↦ Nat.div_add_mod i _
    rw [← hu i,he,hu j]
  · intro z hz
    rw [Poles.directions,List.mem_toFinset,Rectangles.memPairs] at hz
    have hs := pos hn
    have ha : z.1 < side N := by
      have : z.1 ≤ side N - 1 := hz.2.2
      omega
    have hb := lt_trans hz.2.1 ha
    let i := side N*z.1+z.2
    have he : pair N i = z := by
      simp only [pair,i,Nat.mul_add_div hs,Nat.div_eq_of_lt hb,add_zero,Nat.mul_add_mod,
        Nat.mod_eq_of_lt hb,Prod.mk.eta]
    have hl := (Nat.div_lt_iff_lt_mul hs).mp (show (pair N i).1 < side N by rwa [he])
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr hl,?_⟩,he⟩
    rw [ok,he]
    exact ⟨hz.1,hz.2.1⟩

end Third
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
