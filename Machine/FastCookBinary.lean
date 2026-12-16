import FastCookLadder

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

def oneStep (v acc : VecZ) (B : ℤ) := shrink B (times (shrink (16*B) (times acc acc)) v)

theorem product (h1 : u.bound = 1) {v : Digits.Code} (h2 : v.bound = 1) (b : ℕ) :
    (Ladder.mulUnit u v).eval b =
    shrink (2^(4+(b+4))) (times (u.eval (b+4)) (v.eval (b+4))) := by
  simp only [Ladder.mulUnit,limit,Digits.mul,h1,h2,show Digits.extra (1+1+1) = 4 by decide]

theorem progress (hi : i < Ladder.bits k) :
    digitAt b u k (i+1) = oneStep
      (if prefixAt k (i+1)%2=0 then (2^(level b k (i+1)+4),0)
       else shrink (2^(8*i+6)) (u.eval (high b k)))
      (digitAt b u k i) (2^(level b k i)) := by
  simp only [digitAt,Ladder.chain,prefixEq hi]
  rw [product (h1 := rfl) (boundChoose _ _), product (boundChain _ _ _) (boundChain _ _ _),factorEq hi]
  have h := levelEq (b:=b) hi
  rw [show 4+(level b k (i+1)+4) = level b k i by omega,
      show level b k (i+1)+4+4 = level b k i by omega,pow_add (2:ℤ) 4]
  rfl

def state (b : ℕ) (u : Digits.Code) (n i : ℕ) : Fin 9 → ℤ :=
  let v := digitAt b u n i
  let z := u.eval (high b n)
  ![↑(Ladder.bits n-i), ↑n, 2^(Ladder.bits n-i), 2^level b n i, 2^(8*i+6),
    z.1,z.2,v.1,v.2]

def row (B : α → ℕ) (f : α → Digits.Code) (n : α → ℕ) (x : α) := state (B x) (f x) (n x)
def steps (n : α → ℕ) (x : α) := Ladder.bits (n x)
end Power
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
