import FastBrushComplete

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

def pair (N i : ℕ) := (Harmonic.left N i,Harmonic.right N i)
def before (u v : ℕ × ℕ) := u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)

instance : Std.Irrefl before := ⟨fun _ h ↦ by unfold before at h;omega⟩
instance : Std.Antisymm before := ⟨fun _ _ h g ↦ by unfold before at h g;omega⟩

theorem monotone (h : i < j) (hi : Harmonic.active N i) :
    before (pair N i) (pair N j) := by
  have hh := Nat.div_le_div_right (c:=N) h.le
  unfold before pair
  dsimp only
  rcases Nat.eq_or_lt_of_le hh with he|hl
  · have hb : Harmonic.base N i = Harmonic.base N j := by rw [Harmonic.base,Harmonic.base,he]
    have hw : Harmonic.width N i = Harmonic.width N j := by rw [Harmonic.width,Harmonic.width,hb]
    have hm : i%N < j%N := by
      have ha := Nat.div_add_mod i N
      have hz := Nat.div_add_mod j N
      rw [he] at ha
      omega
    rw [Harmonic.left,Harmonic.left,Harmonic.right,Harmonic.right,hb,hw]
    rcases Nat.eq_or_lt_of_le (Nat.div_le_div_right (c:=Harmonic.width N j) hm.le) with hq|hq
    · have ha := Nat.div_add_mod (i%N) (Harmonic.width N j)
      have hz := Nat.div_add_mod (j%N) (Harmonic.width N j)
      rw [hq] at ha
      omega
    · omega
  · have hu : 2*Harmonic.base N i ≤ Harmonic.base N j := by
      rw [Harmonic.base,Harmonic.base,← pow_succ']
      exact Nat.pow_le_pow_right (by decide) hl
    exact Or.inl (lt_of_lt_of_le hi.1 (hu.trans (Nat.le_add_right _ _)))

def enabled (N i : ℕ) : Bool := decide (Harmonic.active N i) && isPrime (Harmonic.left N i)
def visits (N : ℕ) := ((List.range (Harmonic.budget N)).filter (enabled N)).map (pair N)

theorem enabledIff : enabled N i = true ↔ Harmonic.active N i ∧ Rectangles.Sieve.Prime (Harmonic.left N i) := by
  rw [enabled,Bool.and_eq_true,decide_eq_true_eq,primeSpec]

theorem sorted (N : ℕ) : (visits N).Pairwise before := by
  rw [visits,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter (enabled N) List.pairwise_lt_range)
  intro i j hi _ h
  exact monotone h (enabledIff.mp (List.mem_filter.mp hi).2).1

end Order
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
