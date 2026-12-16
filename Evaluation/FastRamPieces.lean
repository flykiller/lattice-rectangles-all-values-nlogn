import FastRamDigits

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {w b : ℕ} {d r : Reg}

def right (d r : Reg) : ℕ → Block
  | 0 => .op .band d r r
  | i+1 => right d r i ▷ .op .shr d d 6

def left (d : Reg) : ℕ → Block
  | 0 => .op .band d d d
  | i+1 => left d i ▷ .op .shl d d 6

def pick (d r : Reg) (i : ℕ) := right d r i ▷ .op .band d d 5

theorem selfAnd (a : Word w) : alu .band a a = a := by
  simp only [alu,Nat.and_self,wrapEq,castVal]

theorem rightSpec (s : Bank w) (z : Word w) (i : ℕ) (hd : d ≠ 6) (hb : (s 6).val = b)
    (r : Reg) :
    Does z (right d r i) s (set s d (((s r).val / radix b^i : ℕ) : Word w)) (i+1) := by
  induction i with
  | zero =>
    simp only [right,pow_zero,Nat.div_one,castVal]
    simpa only [gate,selfAnd] using Does.op (z:=z) s .band d r r
  | succ i ih =>
    let v := (s r).val / radix b^i
    have hv : v < 2^w := (Nat.div_le_self _ _).trans_lt (s r).isLt
    have hx : alu .shr (v:Word w) (s 6) = (((s r).val / radix b^(i+1) : ℕ) : Word w) := by
      apply Fin.ext
      rw [shift,hb,valNat hv,valNat ((Nat.div_le_self _ _).trans_lt (s r).isLt),
        pow_succ,← Nat.div_div_eq_div_mul]
      rfl
    unfold v at hx
    have hr := Does.seq ih (Does.op _ .shr d d 6)
    rw [right]
    simpa only [gate,set,Function.update_self,Function.update_of_ne (Ne.symm hd),hx,
      Function.update_idem] using hr

theorem leftSpec (s : Bank w) (z : Word w) (i : ℕ) (hd : d ≠ 6) (hb : (s 6).val = b)
    (hw : b < w) :
    Does z (left d i) s (set s d (s d * (radix b : Word w)^i)) (i+1) := by
  induction i with
  | zero =>
    simp only [left,pow_zero,mul_one]
    simpa only [gate,selfAnd] using Does.op (z:=z) s .band d d d
  | succ i ih =>
    have hr := Does.seq ih (Does.op _ .shl d d 6)
    rw [left]
    simpa only [gate,set,Function.update_self,Function.update_of_ne (Ne.symm hd),
      shiftLeft _ (s 6) (hb.trans_lt hw),hb,Function.update_idem,pow_succ,mul_assoc] using hr

theorem pickSpec (s : Bank w) (z : Word w) (i : ℕ) (hd : d ≠ 6) (hm : d ≠ 5)
    (hb : (s 6).val = b) (hx : (s 5).val = radix b - 1) (r : Reg) :
    Does z (pick d r i) s (set s d (digit b (s r).val i : Word w)) (i+2) := by
  have hh := Does.seq (rightSpec s z i hd hb r) (Does.op _ .band d d 5)
  let v := (s r).val / radix b^i
  have hv : v < 2^w := (Nat.div_le_self _ _).trans_lt (s r).isLt
  have h : alu .band (v:Word w) (s 5) = (digit b (s r).val i : Word w) := by
    apply Fin.ext
    rw [digitMask _ _ hx,valNat hv]
    exact (valNat ((Nat.mod_le v (radix b)).trans_lt hv)).symm
  unfold v at h
  simpa only [pick,gate,set,Function.update_self,Function.update_of_ne (Ne.symm hm),h,
    Function.update_idem] using hh

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
