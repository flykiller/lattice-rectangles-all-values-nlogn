import FastSpaceLarge

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k B C D K L R : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Service
open Line Line.Fixed RegularCount Tensor World World.Directory Setup Setup.SeriesWork
attribute [local irreducible] Directory.words Relocate.limit

namespace Choose
variable {u v : Code} {t : Bank w}

/-- Register 3 is an endpoint, so only 4 and 5 are available to compare N with
a fixed threshold without changing the request. -/
def constant : ℕ → Block
  | 0 => .one 5 ▷ .op .sub 4 4 4
  | i+1 => constant i ▷ .op .add 4 4 5

def staged (s : Bank w) (x : Word w) : Bank w := set (set s 5 (wrap w 1)) 4 x

theorem length (i : ℕ) : (constant i).len = i+2 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [constant,Block.len,Block.len,ih]

theorem literal (s : Bank w) (z : Word w) (i : ℕ) :
    Does z (constant i) s (staged s i) (i+2) := by
  induction i with
  | zero =>
    have h : Does z (constant 0) s (gate (set s 5 (wrap w 1)) .sub 4 4 4) 2 :=
      .seq (.one ..) (.op ..)
    rw [gate,subEq,sub_self] at h
    simpa only [staged,Nat.cast_zero] using h
  | succ i ih =>
    have h : Does z (constant (i+1)) s (gate (staged s i) .add 4 4 5) (i+2+1) :=
      .seq ih (.op ..)
    have he : gate (staged s i) .add 4 4 5 = staged s (↑(i+1:ℕ)) := by
      change set (staged s i) 4 (alu .add (i:Word w) (wrap w 1)) = _
      rw [addEq,wrapEq,← Nat.cast_add,staged,writeSelf]
      rfl
    rw [he] at h
    exact h

def test (L : ℕ) : Code := .cpu (constant L ▷ .op .lt 4 0 4)

theorem compare (M : Mem w) (hs : (s 0).val = N) (hl : L < 2^w) :
    Run m (test L) s M (staged s (wrap w (if N < L then 1 else 0))) M (L+3) := by
  have g : Does (M 0) (constant L ▷ .op .lt 4 0 4) s (gate (staged s L) .lt 4 0 4)
      (L+2+1) := .seq (literal ..) (.op ..)
  have he : gate (staged s L) .lt 4 0 4 = staged s (wrap w (if N < L then 1 else 0)) := by
    change set (staged s L) 4 (alu .lt (s 0) (L:Word w)) = _
    rw [alu,hs,valNat hl,staged,writeSelf]
    rfl
  rw [he] at g
  exact .cpu g

end Choose
end Cells.Service

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
