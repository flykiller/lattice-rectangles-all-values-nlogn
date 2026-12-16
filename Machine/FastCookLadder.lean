import FastExactComplete
import FastPrepRounded
import FastPrepGenerator

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc World SeriesWork Cells.Setup.Frame
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Panel Panel.Ladder Line.ZTransform
namespace Power
variable {b h r : ℕ} {u : Digits.Code} {z : ℂ}
variable {f : α → Digits.Code} {B : α → ℕ}

def high (b n : ℕ) := b+8*Ladder.bits n+2
def level (b n i : ℕ) := b+8*(Ladder.bits n-i)
def prefixAt (n i : ℕ) := n / 2^(Ladder.bits n-i)
def digitAt (b : ℕ) (u : Digits.Code) (n i : ℕ) :=
  (Ladder.chain (Cached.save (high b n) u) (prefixAt n i) i).eval (level b n i)

theorem final (b : ℕ) (u : Digits.Code) (n : ℕ) :
    digitAt b u n (Ladder.bits n) = (Ladder.raise u n).eval b := by
  simp only [digitAt,prefixAt,level,Nat.sub_self,Nat.mul_zero,pow_zero,Nat.div_one,Nat.add_zero]
  rfl

theorem first (b : ℕ) (u : Digits.Code) (n : ℕ) :
    digitAt b u n 0 = (2^(level b n 0),0) := by
  simp only [digitAt,Ladder.chain,Digits.num,Nat.cast_one,one_mul]

theorem boundChain (u : Digits.Code) (k i : ℕ) : (Ladder.chain u k i).bound = 1 := by
  cases i <;> rfl

theorem boundChoose (u : Digits.Code) (k : ℕ) : (Ladder.choose u k).bound = 1 := by
  unfold Ladder.choose
  split <;> rfl

theorem levelEq (hi : i < Ladder.bits k) : level b k i = level b k (i+1)+8 := by
  unfold level; omega

theorem prefixEq (hi : i < Ladder.bits k) : prefixAt k (i+1) / 2 = prefixAt k i := by
  rw [prefixAt,prefixAt,Nat.div_div_eq_div_mul,← pow_succ]
  rw [show Ladder.bits k-(i+1)+1 = Ladder.bits k-i by omega]

theorem prefixBound (hi : i ≤ Ladder.bits k) : prefixAt k i < 2^i := by
  rw [prefixAt,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.add_sub_of_le hi]
  exact Ladder.enough _

theorem factorEq (hi : i < Ladder.bits k) :
    (Ladder.choose (Cached.save (high b k) u) (prefixAt k (i+1))).eval (level b k (i+1)+4) =
      if prefixAt k (i+1) % 2 = 0 then (2^(level b k (i+1)+4),0)
      else shrink (2^(8*i+6)) (u.eval (high b k)) := by
  have hh : level b k (i+1)+4+2 ≤ high b k := by unfold level high; omega
  have he : high b k-(level b k (i+1)+4) = 8*i+6 := by unfold high level; omega
  unfold Ladder.choose
  split
  · simp only [Digits.num,Nat.cast_one,one_mul]
  · simp only [Cached.save,Cached.stored,limit,ite_eq_left hh,he]

end Power
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
