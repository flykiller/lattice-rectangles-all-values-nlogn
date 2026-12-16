import FastRamLookup

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b off : ℕ} {x y z : Word w} {s : Bank w} {M : Mem w}

def addDigit (i j : ℕ) : Code :=
  lookup i j ⋆ₘ .cpu (left 3 (i+j)) ⋆ₘ .cpu (.op .add 2 2 3)

theorem leftLen (d : Reg) (i : ℕ) : (left d i).len = i+1 := by
  induction i <;> simp [left,Block.len, *]

theorem rightLen (d r : Reg) (i : ℕ) : (right d r i).len = i+1 := by
  induction i <;> simp [right,Block.len, *]

theorem addDigitLen (i j : ℕ) : (addDigit i j).len = 2*(i+j)+10 := by
  simp only [addDigit,lookup,pick,address,Code.len,Block.len,leftLen,rightLen]
  omega

theorem addDigitSpec (ht : DigitTable m b off M) (hs : ProductState b off x y z s) (i j : ℕ) :
    ∃ t, Run m (addDigit i j) s M t M (addDigit i j).len ∧
      ProductState b off x y (z + ((radix b^i * digit b x.val i : ℕ) : Word w) *
        ((radix b^j * digit b y.val j : ℕ) : Word w)) t := by
  obtain ⟨t,hr,hu,hv⟩ := lookupSpec ht hs i j
  let v := t 3 * (radix b : Word w)^(i+j)
  let t₁ := set t 3 v
  have he : v = ((radix b^i * digit b x.val i : ℕ) : Word w) *
      ((radix b^j * digit b y.val j : ℕ) : Word w) := by
    unfold v
    rw [hv,termEq]
  have hl := leftSpec (d:=3) t (M 0) (i+j) (by decide) hu.shift hu.width
  refine ⟨gate t₁ .add 2 2 3,?_,hu.width,hu.first,hu.second,?_,hu.mask,hu.shift,hu.base⟩
  · rw [addDigitLen,show 2*(i+j)+10 = i+j+8+(i+j+1+1) by omega]
    exact .seq hr (.seq (.cpu hl) (.cpu (.op ..)))
  · change alu .add (t 2) v = _
    rw [addEq,hu.acc,he]

def addRow (i : ℕ) : ℕ → Code
  | 0 => .cpu (.op .band 2 2 2)
  | j+1 => addRow i j ⋆ₘ addDigit i j

theorem addRowSpec (ht : DigitTable m b off M) (hs : ProductState b off x y z s) (i k : ℕ) :
    ∃ t, Run m (addRow i k) s M t M (addRow i k).len ∧
      ProductState b off x y (z + ((radix b^i * digit b x.val i : ℕ) : Word w) *
        (part b y.val k : Word w)) t := by
  induction k with
  | zero =>
    refine ⟨gate s .band 2 2 2, .cpu (.op ..),hs.width,hs.first,hs.second,?_,
      hs.mask,hs.shift,hs.base⟩
    change alu .band (s 2) (s 2) = _
    simp [part,Nat.mod_one,selfAnd,hs.acc]
  | succ k ih =>
    obtain ⟨t,hr,hu⟩ := ih
    obtain ⟨v,hv,he⟩ := addDigitSpec ht hu i k
    rw [partStep,Nat.cast_add,mul_add,← add_assoc]
    exact ⟨v,.seq hr hv,he⟩

def rows (k : ℕ) : ℕ → Code
  | 0 => .cpu (.op .sub 2 2 2)
  | i+1 => rows k i ⋆ₘ addRow i k

theorem rowsSpec (ht : DigitTable m b off M) (hs : ProductState b off x y z s) (k l : ℕ) :
    ∃ t, Run m (rows k l) s M t M (rows k l).len ∧
      ProductState b off x y ((part b x.val l : Word w) * (part b y.val k : Word w)) t := by
  induction l with
  | zero =>
    refine ⟨gate s .sub 2 2 2, .cpu (.op ..),hs.width,hs.first,hs.second,?_,
      hs.mask,hs.shift,hs.base⟩
    change alu .sub (s 2) (s 2) = _
    simp [part,Nat.mod_one,subEq]
  | succ l ih =>
    obtain ⟨t,hr,hu⟩ := ih
    obtain ⟨v,hv,he⟩ := addRowSpec ht hu l k
    rw [partStep,Nat.cast_add,add_mul]
    exact ⟨v,.seq hr hv,he⟩

-- The program depends only on the chosen word multiplier a.
def multiplyCode (a : ℕ) := rows (count a) (count a)

theorem multiplySpec {a : ℕ} (ht : DigitTable m b off M)
    (hs : ProductState b off x y z s) (hk : w ≤ b*count a) :
    ∃ t, Run m (multiplyCode a) s M t M (multiplyCode a).len ∧
      ProductState b off x y (x*y) t := by
  obtain ⟨t,hr,hu⟩ := rowsSpec ht hs (count a) (count a)
  rw [partEnd x hk,partEnd y hk,castVal,castVal] at hu
  exact ⟨t,hr,hu⟩

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
