import FastRamProduct
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ} {x y : ℤ}

-- For a negative numerator -(m+1), use m and complement the quotient.
def payload : ℤ → ℕ
  | .ofNat a => a
  | .negSucc a => a

theorem payloadBound (hx : Width.Small R x) : payload x ≤ 2^R := by
  have hh : x.natAbs ≤ 2^R := by
    unfold Width.Small at hx
    rw [← Int.natCast_natAbs] at hx
    exact_mod_cast hx
  cases x <;> simp only [payload,Int.natAbs] at * <;> omega

theorem minusOne (n : ℕ) :
    (-1:Word w) - ((Int.negSucc n:ℤ):Word w) = (n:Word w) ∧
    (-1:Word w) - (n:Word w) = ((Int.negSucc n:ℤ):Word w) := by
  rw [show Int.negSucc n = -((n:ℤ)+1) from rfl]
  push_cast
  constructor <;> ring

def signFlag (s : Bank w) := (s 7).val = 0

def foldStart : Block :=
  .one 3 ▷ .op .sub 6 6 6 ▷ .op .sub 6 6 3 ▷ .op .shr 7 0 5 ▷
  .guard 7 (.op .sub 0 6 0)

theorem signedFlag (hx : Width.Small R x) (hw : R+1 < w) :
    (alu .shr (x:Word w) ((w-1:ℕ):Word w)).val = 0 ↔ 0 ≤ x := by
  rw [shift,valNat (by have := Nat.lt_two_pow_self (n:=w); omega),Nat.div_eq_zero_iff,or_iff_right (by positivity)]
  have he : |x| < (2:ℤ)^(w-1) :=
    lt_of_le_of_lt hx (pow_lt_pow_right₀ (by decide) (by omega))
  have hm : (2:ℤ)^w = (2:ℤ)^(w-1)*2 := by
    conv => lhs; rw [show w=w-1+1 by omega,pow_succ]
  have hl := abs_lt.mp he
  by_cases h : 0 ≤ x
  · have hh := valSigned (w:=w) h (by omega)
    exact iff_of_true (by exact_mod_cast (show ((x:Word w).val:ℤ) < 2^(w-1) by omega)) h
  · have hc : (((2:ℤ)^w : ℤ):Word w) = 0 := by
      rw [← show ((2^w:ℕ):ℤ) = 2^w by push_cast; rfl,Int.cast_natCast]
      exact Fin.ext (by rw [Fin.val_natCast,Nat.mod_self];rfl)
    have hh := valSigned (w:=w) (x:=2^w+x) (by omega) (by omega)
    rw [Int.cast_add,hc,zero_add] at hh
    exact iff_of_false (not_lt.mpr (by exact_mod_cast
      (show (2:ℤ)^(w-1) ≤ ((x:Word w).val:ℤ) by omega))) h

theorem foldSpec (hx : Width.Small R x) (hw : R+1 < w) (z : Word w) (s : Bank w)
    (h0 : s 0 = (x:Word w)) (h5 : s 5 = ((w-1:ℕ):Word w)) :
    ∃ t, Bound z foldStart s t 6 ∧ t 0 = (payload x:Word w) ∧ t 1 = s 1 ∧
      t 4 = s 4 ∧ t 6 = -1 ∧ (signFlag t ↔ 0 ≤ x) := by
  let a := set s 3 (wrap w 1)
  let b := gate a .sub 6 6 6
  let c := gate b .sub 6 6 3
  let d := gate c .shr 7 0 5
  have hf : (d 7).val = 0 ↔ 0 ≤ x := by
    change (alu .shr (s 0) (s 5)).val = 0 ↔ _
    rw [h0,h5]; exact signedFlag hx hw
  have hc : d 6 = -1 := by
    change alu .sub (alu .sub (s 6) (s 6)) (wrap w 1) = _
    rw [subEq,subEq,sub_self,wrapEq,Nat.cast_one,zero_sub]
  have ha := Does.one (z:=z) s 3
  cases x with
  | ofNat n =>
    have hh : (d 7).val = 0 := hf.mpr (Int.natCast_nonneg _)
    refine ⟨d,?_,h0,rfl,rfl,hc,hf⟩
    exact (ha.seq ((Does.op a .sub 6 6 6).seq ((Does.op b .sub 6 6 3).seq
      ((Does.op c .shr 7 0 5).seq (.skip hh))))).bound.up (by decide)
  | negSucc n =>
    have hh : (d 7).val ≠ 0 := mt hf.mp (by omega)
    refine ⟨gate d .sub 0 6 0,?_,?_,rfl,rfl,hc,hf⟩
    · exact (ha.seq ((Does.op a .sub 6 6 6).seq ((Does.op b .sub 6 6 3).seq
        ((Does.op c .shr 7 0 5).seq (.take hh (.op d .sub 0 6 0)))))).bound
    · change alu .sub (d 6) (s 0) = _
      rw [subEq,hc,h0]; exact (minusOne n).1

