import FastDivisionSpill

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m b a k : ℕ} {s : Bank w} {M : Mem w} {x d h : Word w}
  {p : Word w × Word w}

open Assignment

def improve : List Assignment :=
  [.binary 1 2 5 .mul,
   .binary 3 3 6 (.op .add),
   .binary 6 5 5 (.op .sub),
   .binary 2 5 2 .mul,
   .binary 3 3 3 .mul]

theorem improveLen (a : ℕ) : (Assignment.program a improve).len = 3*ticks a+99 := by
  simp only [improve,Assignment.program,Assignment.emit,Code.len,stepAtLen,Arithmetic.emit,Block.len]
  have := ticksEq a
  omega

theorem improveState (he : DivisionState x d p h M) :
    DivisionState x d (reciprocalStep d p) h (execute M improve) := by
  refine ⟨he.dividend,he.divisor,?_,?_,he.exponent⟩
  · change M 2 * alu .sub (alu .add (M 3) (M 3)) (M 1*M 2) = _
    rw [he.first,he.second,he.divisor]
    rfl
  · change M 3 * M 3 = _
    rw [he.second]
    rfl

def refinePair (a : ℕ) : ℕ → Code
  | 0 => .cpu (.one 3)
  | k+1 => refinePair a k ⋆ₘ Assignment.program a improve

theorem refinePairLen (a k : ℕ) :
    (refinePair a k).len = 1+k*(3*ticks a+99) := by
  induction k with
  | zero => simp [refinePair,Code.len,Block.len]
  | succ k ih =>
    rw [refinePair,Code.len,improveLen,ih,Nat.succ_mul k,add_assoc]

theorem refinePairSpec (ht : ArithmeticTables m N b M) (hs : Registers N b s) (hn : 8 ≤ N)
    (hb : b < w) (ha : w ≤ b*count a) (he : DivisionState x d p h M) (k : ℕ) :
    ∃ t T, Run m (refinePair a k) s M t T (refinePair a k).len ∧
      Registers N b t ∧ ArithmeticTables m N b T ∧ DivisionState x d (iterations d p k) h T ∧
      ∀ i ≥ 7, T i = M i := by
  induction k with
  | zero => exact ⟨set s 3 (wrap w 1),M,.cpu (.one ..),⟨hs.shift,hs.mask,hs.base⟩,ht,he,
      fun _ _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨r,R,hc,hg,hu,hr,hi⟩ := ih
    have hl : slots improve ≤ 7 := by decide
    obtain ⟨t,hj,hs',ht'⟩ := programSpec hu hg hb ha (hl.trans (by omega))
    exact ⟨t,_,hc.seq hj,hs',ht',improveState hr,
      fun i hi' ↦ (preserved (hl.trans hi')).trans (hi i hi')⟩


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
