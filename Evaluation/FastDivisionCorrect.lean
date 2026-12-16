import FastDivisionNewton

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m b a k : ℕ} {s : Bank w} {M : Mem w} {x d h : Word w}
  {p : Word w × Word w}

open Assignment

/-- The trial quotient can be short by one. The final two stores update the
    quotient and remainder without changing either of the source cells. -/
def correct : List Assignment :=
  [.literal 7 1,
   .binary 0 2 2 .mul,
   .binary 2 4 2 (.op .shr),
   .binary 2 1 5 .mul,
   .binary 0 5 5 (.op .sub),
   .binary 5 1 6 (.op .lt),
   .binary 7 6 6 (.op .sub),
   .binary 2 6 2 (.op .add),
   .binary 6 1 6 .mul,
   .binary 5 6 3 (.op .sub)]

theorem correctLen (a : ℕ) : (Assignment.program a correct).len = 3*ticks a+197 := by
  simp only [correct,Assignment.program,Assignment.emit,Code.len,stepAtLen,Arithmetic.emit,Block.len,
    addressAtLen,storeAtLen]
  have := ticksEq a
  omega

theorem correctState (he : DivisionState x d p h M) :
    DivisionState x d (finishQuotient x d p.1 h) h (execute M correct) := by
  let q := alu .shr (M 0 * M 2) (M 4)
  let r := alu .sub (M 0) (q*M 1)
  let inc := alu .sub ((1:ℕ):Word w) (alu .lt r (M 1))
  refine ⟨he.dividend,he.divisor,?_,?_,he.exponent⟩
  · change alu .add q inc = _
    unfold inc r q
    rw [he.dividend,he.divisor,he.first,he.exponent,Nat.cast_one]
    rfl
  · change alu .sub r (inc*M 1) = _
    unfold inc r q
    rw [he.dividend,he.divisor,he.first,he.exponent,Nat.cast_one]
    rfl

theorem correctSpec (ht : ArithmeticTables m N b M) (hs : Registers N b s) (hn : 8 ≤ N)
    (hb : b < w) (ha : w ≤ b*count a) (he : DivisionState x d p h M) :
    ∃ t T, Run m (Assignment.program a correct) s M t T (Assignment.program a correct).len ∧
      Registers N b t ∧ ArithmeticTables m N b T ∧
      DivisionState x d (finishQuotient x d p.1 h) h T ∧ ∀ i ≥ 8, T i = M i := by
  have hl : slots correct ≤ 8 := by decide
  obtain ⟨t,hj,hs',ht'⟩ := programSpec ht hs hb ha (hl.trans hn)
  exact ⟨t,_,hj,hs',ht',correctState he,fun _ hi ↦ preserved (hl.trans hi)⟩


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
