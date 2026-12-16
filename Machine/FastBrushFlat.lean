import FastBrushState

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
namespace Chunk
variable {d' r b u : ℕ}

theorem rectangular {δ : Type} [AddCommMonoid δ] (m r : ℕ) (hr : 0 < r) (f : ℕ → ℕ → δ) :
    (∑ i ∈ range (m*r), f (i/r) (i%r)) = ∑ a ∈ range m, ∑ b ∈ range r, f a b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    congr 1
    refine sum_congr rfl ?_
    intro i hi
    have hu := mem_range.mp hi
    rw [Nat.mul_comm m r,Nat.mul_add_div hr,Nat.div_eq_of_lt hu,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hu]

theorem shifts (N : ℕ) (f : ℤ → VecZ) :
    (∑ i ∈ range (nodeCount N), f (shift N i)) =
      ∑ k ∈ Spread.nodes (wideWidth N), f k := by
  rw [← TwoPass.offsetSum,TwoPass.offsets,List.map_map,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  simp only [nodeCount,shift,widthEq,Function.comp_apply]

noncomputable def addend (N : ℕ) (ord : Bool) (i r j : ℕ) :=
  if live N i then piece N ord (source N i) (shift N r) j else 0

theorem batch (N : ℕ) (ord : Bool) (b j : ℕ) : stage N ord (b+1) j =
    stage N ord b j + ∑ i ∈ range (entries N),
      addend N ord (b*length N+i/nodeCount N) (i%nodeCount N) j := by
  rw [stage,stage,Nat.succ_mul,sum_range_add,entries]
  rw [rectangular _ _ (nodesPos N) (fun u r ↦ addend N ord (b*length N+u) r j)]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  simp only [row,addend,sum_ite_irrel,sum_const_zero]
  split
  · exact (shifts N (fun k ↦ piece N ord _ k j)).symm
  · rfl

end Chunk
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
