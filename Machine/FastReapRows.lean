import FastReapOrder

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
namespace Order
variable {u v : ℕ × ℕ} {l : ℕ}

def row (p k : ℕ) := (List.range k).map fun i ↦ (p,i+1)
def rows (N : ℕ) := (primes N).flatMap (fun p ↦ row p (N/p))

theorem rowMem : u ∈ row k l ↔ u.1 = k ∧ 0 < u.2 ∧ u.2 ≤ l := by
  rw [row,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨rfl,Nat.succ_pos _,List.mem_range.mp hi⟩
  · rintro ⟨h,hp,hl⟩
    exact ⟨u.2-1,List.mem_range.mpr (by omega),Prod.ext h.symm (by dsimp;omega)⟩

theorem ordered (N : ℕ) : (rows N).Pairwise before := by
  rw [rows,List.pairwise_flatMap]
  constructor
  · intro p _
    rw [row,List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h ↦ Or.inr ⟨rfl,Nat.succ_lt_succ h⟩)
  · apply (List.Pairwise.filter isPrime List.pairwise_lt_range).imp
    intro a b hab x hx y hy
    exact Or.inl (by rw [(rowMem.mp hx).1,(rowMem.mp hy).1];exact hab)

theorem tableMem : u ∈ rows N ↔ Rectangles.Sieve.Prime u.1 ∧ 0 < u.2 ∧ u.1*u.2 ≤ N := by
  rw [rows,List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,hu⟩
    obtain ⟨he,hv,hl⟩ := rowMem.mp hu
    have hg := (primeSpec p).mp (List.mem_filter.mp hp).2
    rw [he]
    exact ⟨hg,hv,by rw [mul_comm];exact (Nat.le_div_iff_mul_le (by have := hg.1;omega)).mp hl⟩
  · rintro ⟨hp,hv,he⟩
    have hl := (Nat.le_mul_of_pos_right _ hv).trans he
    refine ⟨u.1,List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hl),
      (primeSpec _).mpr hp⟩,rowMem.mpr ⟨rfl,hv,?_⟩⟩
    exact (Nat.le_div_iff_mul_le (by have := hp.1;omega)).mpr (by rwa [mul_comm])

theorem visitsMem : u ∈ visits N ↔ Rectangles.Sieve.Prime u.1 ∧ 0 < u.2 ∧ u.1*u.2 ≤ N := by
  rw [visits,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨ha,hp⟩ := enabledIff.mp (List.mem_filter.mp hi).2
    exact ⟨hp,Harmonic.rightPos ..,ha.2⟩
  · rintro ⟨hp,hv,he⟩
    obtain ⟨i,hi,ha,hg,hm⟩ := Harmonic.cover (by have := hp.1;omega) hv he
    exact ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,enabledIff.mpr ⟨ha,hg.symm ▸ hp⟩⟩,
      Prod.ext hg hm⟩

theorem coincide (N : ℕ) : visits N = rows N :=
  (sorted N).eq_of_mem_iff (ordered N) (fun _ ↦ visitsMem.trans tableMem.symm)

end Order
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
