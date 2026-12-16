import FastReapLoop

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
namespace Exit
variable {r t : Bank w} {D b d j' : ℕ}

def correct (N : ℕ) (T : Mem w) :=
  ∀ i < N, (T i).val = (Rectangles.Geometry.rectangles (i+1)).card

theorem word (hn : 2^32 ≤ N) (hi : i < N) (hw : 8*precision N+6 ≤ w) :
    ((Answers.atIndex N i : Word w)).val = (Rectangles.Geometry.rectangles (i+1)).card := by
  have hh := Answers.bits hn hi
  rw [Answers.correct hn hi,abs_of_nonneg (by positivity)] at hh
  have hl : (Rectangles.Geometry.rectangles (i+1)).card < 2^(8*precision N+6) := by
    exact_mod_cast hh
  rw [Answers.correct hn hi,Int.cast_natCast]
  exact valNat (hl.trans_le (Nat.pow_le_pow_right (by decide) hw))

theorem done (hn : 2^32 ≤ N) (hw : 8*precision N+6 ≤ w)
    (h : copied N N T) : correct N T := by
  intro i hi
  rw [h i hi]
  exact word hn hi hw

def save : Fragment where
  code _ _ := copy
  cost _ _ := 46
  length _ _ _ := by rw [length];decide
  cubic _ := Cubic.const _

theorem cost (N : ℕ) : 9*N+37 ≤ 46*((N+1)*precision N) := by
  have := Nat.le_mul_of_pos_right (N+1) (precisionPos N)
  omega

theorem continuation :
    ∃ (u : Fragment) (L C : ℕ),
      ∀ {N m a c w : ℕ}, L ≤ N → C ≤ c → 14 ≤ a → Size N w a c →
      Arena.endAt Answers.solved N ≤ m →
      Fills N m w (u.cost a c) (u.code a c) (correct N) := by
  obtain ⟨u,L,C,t⟩ := prepare
  refine ⟨u.seq save,L,C,?_⟩
  intro N m a c w hl hc ha g hm s M hr hb
  obtain ⟨r,R,b,hd,ht,hp⟩ := t hl hc g hm s M hr hb
  obtain ⟨v,V,hs,hv⟩ := execute hp g.large ((endEq N).trans_le hm) hr.tables.room.fits r
  refine ⟨v,V,_,hd.seq hs,?_,done g.large ?_ hv⟩
  · change _ ≤ (u.cost a c+46)*(N+1)*precision N
    rw [Nat.mul_assoc,Nat.add_mul]
    rw [Nat.mul_assoc] at ht
    exact Nat.add_le_add ht (cost _)
  · have := Nat.mul_le_mul_right (precision N) ha
    have := precisionPos N
    rw [g.width]
    omega

end Exit
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
