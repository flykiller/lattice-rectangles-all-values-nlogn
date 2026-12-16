import FastRamService

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b off a N i k : ℕ} {s : Bank w} {M : Mem w}

/-- Registers 3 and 4 are scratch. Fixed slot numbers are part of the program. -/
def addressAt : ℕ → Block
  | 0 => .one 3 ▷ .op .sub 4 4 4
  | i+1 => addressAt i ▷ .op .add 4 4 3

def scratch (s : Bank w) (i : ℕ) := set (set s 3 (wrap w 1)) 4 (i:Word w)

theorem addressAtLen (i : ℕ) : (addressAt i).len = i+2 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [addressAt,Block.len,Block.len,ih]

theorem writeSelf {d : Reg} (s : Bank w) (x y : Word w) : set (set s d x) d y = set s d y :=
  Function.update_idem ..

theorem addressAtSpec (s : Bank w) (z : Word w) (i : ℕ) :
    Does z (addressAt i) s (scratch s i) (i+2) := by
  induction i with
  | zero =>
    have h : Does z (addressAt 0) s (gate (set s 3 (wrap w 1)) .sub 4 4 4) 2 :=
      .seq (.one ..) (.op ..)
    rw [gate,subEq,sub_self] at h
    simpa only [scratch,Nat.cast_zero] using h
  | succ i ih =>
    have h : Does z (addressAt (i+1)) s (gate (scratch s i) .add 4 4 3) (i+2+1) :=
      .seq ih (.op ..)
    have he : gate (scratch s i) .add 4 4 3 = scratch s (i+1) := by
      change set (scratch s i) 4 (alu .add (i:Word w) (wrap w 1)) = _
      rw [addEq,wrapEq,← Nat.cast_add,scratch,writeSelf]
      rfl
    rw [he] at h
    exact h

def loadAt (d : Reg) (i : ℕ) : Code := .cpu (addressAt i) ⋆ₘ .read d 4
def storeAt (i : ℕ) : Code := .cpu (addressAt i) ⋆ₘ .write 4 2

theorem loadAtSpec (s : Bank w) (M : Mem w) (d : Reg) (hi : i < m) (hm : m ≤ 2^w) :
    Run m (loadAt d i) s M (set (scratch s i) d (M i)) M (i+3) := by
  have he : (scratch s i 4).val = i := valNat (hi.trans_le hm)
  have h := Run.read (m:=m) (scratch s i) M d 4 (he.trans_lt hi)
  rw [he] at h
  exact Run.seq (i:=i+2) (j:=1) (.cpu (addressAtSpec s (M 0) i)) h

theorem storeAtSpec (s : Bank w) (M : Mem w) (hi : i < m) (hm : m ≤ 2^w) :
    Run m (storeAt i) s M (scratch s i) (Function.update M i (s 2)) (i+3) := by
  have he : (scratch s i 4).val = i := valNat (hi.trans_le hm)
  have h := Run.write (m:=m) (scratch s i) M 4 2 (he.trans_lt hi)
  rw [he] at h
  exact Run.seq (i:=i+2) (j:=1) (.cpu (addressAtSpec s (M 0) i)) h

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
