import FastRamDivide
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


variable {d : ℕ}

theorem divideSpec (hw : 0 < w) (z : Word w) (s : Bank w) (hd : 0 < d)
    (hy : (s 1).val = d*(s 4).val) (hx : (s 0).val < 2*(s 1).val)
    (hk : (s 4).val = 2^k) :
    ∃ t, Bound z division s t (12*(k+1)+1) ∧ Saved s t ∧
      t 2 = s 2 + (((s 0).val/d:ℕ):Word w) := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero] at hk
    obtain ⟨t,⟨j,hj,ht⟩,hs,_,h4,hr,hq⟩ := divPass hw z s hd hy hx
    let r := gate t .sub 3 3 3
    have hz : (r 4).val = 0 := by change (t 4).val = _; omega
    rw [hk,mul_one] at hy
    rw [Nat.div_eq_of_lt (by omega : (t 0).val < d),Nat.cast_zero,add_zero] at hq
    exact ⟨r,⟨j+3+1,by omega,.more (by omega) ht (.stop hz)⟩,hs,hq⟩
  | succ k ih =>
    obtain ⟨t,⟨j,hj,ht⟩,hs,h1,h4,hr,hq⟩ := divPass hw z s hd hy hx
    let r := gate t .sub 3 3 3
    have hz : (s 4).val ≠ 0 := by rw [hk]; positivity
    rw [pow_succ] at hk
    have hm : (r 4).val = 2^k := by change (t 4).val = _; omega
    have hy' : (r 1).val = d*(r 4).val := by
      change (t 1).val = d*(r 4).val
      rw [h1,hy,hk,← mul_assoc,hm,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    have hx' : (r 0).val < 2*(r 1).val := by
      rw [hy',hm]
      rw [hy,hk,← mul_assoc] at hr
      change (t 0).val < _
      omega
    obtain ⟨u,⟨l,hl,hu⟩,hu',he⟩ := ih r hy' hx' hm
    have hkeep : Saved t r := ⟨rfl,rfl,rfl⟩
    exact ⟨u,⟨j+3+l,by omega,.more hz ht hu⟩,hs.trans (hkeep.trans hu'),he.trans hq⟩

-- r0 contains the dividend. r1 contains the divisor and r4 the top bit
-- index. The quotient is returned in r2. Registers 5,6,7 survive.
def quotient : Block :=
  .op .shl 1 1 4 ▷ .one 3 ▷ .op .shl 4 3 4 ▷ .op .sub 2 2 2 ▷ division

theorem shiftL (x : Word w) (hb : b < w) :
    alu .shl x (b:Word w) = x*2^b := by
  simp only [alu,valNat (hb.trans Nat.lt_two_pow_self),ite_eq_left hb,Nat.shiftLeft_eq,
    wrapEq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,castVal]

theorem quotientSpec (z : Word w) (s : Bank w) (hd : 0 < d) (hk : k < w)
    (hy : s 1 = (d:Word w)) (hb : s 4 = (k:Word w))
    (hfit : d*2^k < 2^w) (hx : (s 0).val < 2*(d*2^k)) :
    ∃ t, Bound z quotient s t (12*(k+1)+5) ∧ Saved s t ∧
      t 2 = (((s 0).val/d:ℕ):Word w) := by
  let a := gate s .shl 1 1 4
  let b := set a 3 (wrap w 1)
  let c := gate b .shl 4 3 4
  let r := gate c .sub 2 2 2
  have h4 : (r 4).val = 2^k := by
    change (alu .shl (wrap w 1) (s 4)).val = _
    rw [wrapEq,Nat.cast_one,hb,power hk]
    have he := valNat (show 2^k < 2^w from Nat.pow_lt_pow_right (by decide) hk)
    rw [Nat.cast_pow,Nat.cast_ofNat] at he
    exact he
  have h1 : (r 1).val = d*2^k := by
    change (alu .shl (s 1) (s 4)).val = _
    rw [hy,hb,shiftL _ hk]
    have he := valNat hfit
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he
    exact he
  obtain ⟨t,ht,hs,he⟩ := divideSpec (by omega) z r hd (by rw [h4,h1])
    (by rw [h1]; exact hx) h4
  rw [show r 2 = 0 from Fin.ext (clear c 2),zero_add] at he
  refine ⟨t,?_,(show Saved s r from ⟨rfl,rfl,rfl⟩).trans hs,he⟩
  exact ((Does.op s .shl 1 1 4).bound.seq ((Does.one a 3).bound.seq
    ((Does.op b .shl 4 3 4).bound.seq ((Does.op c .sub 2 2 2).bound.seq ht)))).up (by omega)

