import FastReapCut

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
namespace Reap
open Ledger Ledger.Strand Safe
open Finset Rectangles.Sieve Rectangles.FastSieve Brush
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Pass
variable {ord : Bool} {r : ℕ} {u : ℕ × ℕ} {f : Rectangles.Sieve.Table}

theorem partialBound (hn : 2^32 ≤ N) (ord : Bool) (hj : 0 < j) (hu : j ≤ N)
    (ps : List ℕ) (hp : Rectangles.FastSieve.valid ps) (r : ℕ) :
    Rectangles.FastSieve.bounded N (applyList ord
      ((ps.flatMap (fun p ↦ Order.row p (N/p))).drop r) (Brush.estimates N ord) j) := by
  induction ps generalizing r with
  | nil =>
    simpa only [List.flatMap_nil,List.drop_nil,applyList,List.foldr_nil,Rectangles.Sieve.run]
      using stageBound (Brush.ready hn) ord hp hj hu
  | cons p ps ih =>
    have hv : Rectangles.FastSieve.valid ps :=
      ⟨hp.1.of_cons,fun k hk ↦ hp.2 k (List.mem_cons_of_mem _ hk)⟩
    have hl := (hp.2 p List.mem_cons_self).1
    rw [List.flatMap_cons]
    by_cases hr : r ≤ (Order.row p (N/p)).length
    · rw [List.drop_append_of_le_length hr,append,many]
      rcases extreme (by omega : 0 < p) ord r (N/p) j
        (Rectangles.Sieve.run N ord (Brush.estimates N ord) ps) with h|h
      · rw [h]
        exact stageBound (Brush.ready hn) ord hv hj hu
      · rw [h,oneRow]
        exact stageBound (Brush.ready hn) ord hp hj hu
    · rw [List.drop_append,List.drop_eq_nil_of_le (le_of_not_ge hr),List.nil_append]
      exact ih hv _

theorem suffix (N i : ℕ) : path N i <:+ Order.rows N := by
  rw [← Order.coincide]
  exact ((List.drop_suffix _ _).filter (Order.enabled N)).map (Order.pair N)

theorem bounded (hn : 2^32 ≤ N) (ord : Bool) (i : ℕ) (hj : 0 < j) (hu : j ≤ N) :
    Rectangles.FastSieve.bounded N (state N ord i j) := by
  have hp : Rectangles.FastSieve.valid (primes N) :=
    ⟨List.Pairwise.filter isPrime List.nodup_range,
      fun k hk ↦ (primeSpec _).mp (List.mem_filter.mp hk).2⟩
  obtain ⟨l,hl⟩ := suffix N i
  have hh := partialBound hn ord hj hu _ hp l.length
  change Rectangles.FastSieve.bounded N
    (applyList ord ((Order.rows N).drop l.length) (Brush.estimates N ord) j) at hh
  rwa [← hl,List.drop_left] at hh

theorem recovered (hn : 2^32 ≤ N) (ord : Bool) (hj : 0 < j) (hu : j ≤ N) :
    state N ord (Harmonic.budget N) j = Rectangles.primitive N ord j := by
  rw [finish]
  exact sieveCorrect N ord _ _ (fun i hi hi' ↦ (Brush.ready hn ord i hi hi').trans
    (Rectangles.convolution N i ord hi hi')) j hj hu

end Pass
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
