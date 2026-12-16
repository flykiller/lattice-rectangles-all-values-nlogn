import FastIndexBoth

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N a : ℕ} 

open Line Level Assignment

namespace Assignment

/-- Count the emitted instructions without the trailing scratch instruction
    of the empty assignment list. -/
def cost (a : ℕ) (xs : List Assignment) := (Assignment.program a xs).len - 1

theorem lenCost (a : ℕ) (xs : List Assignment) :
    (Assignment.program a xs).len = cost a xs + 1 := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    unfold cost
    rw [Assignment.program,Code.len,ih]
    omega

theorem costCons (a : ℕ) (u : Assignment) (us : List Assignment) :
    cost a (u :: us) = (u.emit a).len + cost a us := by
  rw [cost,Assignment.program,Code.len,lenCost a us]
  omega

theorem costAppend (a : ℕ) (xs ys : List Assignment) :
    cost a (xs ++ ys) = cost a xs + cost a ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons u us ih =>
    rw [List.cons_append,costCons,costCons,ih,Nat.add_assoc]

theorem copyLen (a i k : ℕ) : ((copyAt i k).emit a).len = i+i+k+10 := by
  rw [copyAt,Assignment.emit,stepAtLen]
  rfl

theorem passLen (a i j z k : ℕ) :
    cost a (pass i j z k) = 2*ticks a+986+2*(i+j+z)+3*k := by
  have he := indexLen a
  rw [lenCost] at he
  have hz : cost a [] = 0 := rfl
  simp only [pass,costAppend,loadLayer,saveIndex,costCons,copyLen,hz]
  omega

theorem prefixLen (a k : ℕ) : cost a (indexPrefix k) = 6*ticks a+3417+9*k := by
  simp only [indexPrefix,lowerPass,upperPass,costAppend,passLen]
  omega

theorem bothLen (a : ℕ) : (Assignment.program a indexBoth).len = 12*ticks a+7670 := by
  have hr : cost a startRight = 146 := rfl
  have hl : cost a startLeft = 68 := rfl
  rw [lenCost]
  simp only [indexBoth,costAppend,prefixLen,hr,hl]
  omega

theorem bothSpace (hn : 2^32 ≤ N) (ha : 7 ≤ a) :
    (Assignment.program a indexBoth).len < 2^(a*precision N) := by
  have hp := (RegularCount.largeGrid hn).room
  rw [Nat.lt_iff_add_one_le,bothLen]
  calc
    12*ticks a+7670+1 ≤ 2^14*(a+1)^3 := by
      unfold ticks
      ring_nf
      omega
    _ ≤ 2^14*(2^a)^3 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=a)) _)
    _ = 2^(14+a*3) := by rw [pow_add,pow_mul]
    _ ≤ 2^(a*precision N) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith only [ha,hp])

end Assignment

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
