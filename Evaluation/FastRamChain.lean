import FastRamRound
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


def squareBody : Block :=
  squareBlock ▷ roundBlock ▷ .one 3 ▷ .op .sub 7 7 3

def chain : Block := .loop 7 squareBody

theorem squareBodySpec (z : Word w) (s : Bank w) {v : VecZ} (h : Holds s v)
    (hs : s 6 = (b:Word w)) (hb : b+1 < w) (hr : R+1 < w) (hraw : Width.ShrinkFits R (Fixed.times v v) b)
    (hk : s 7 = ((k+1:ℕ):Word w)) :
    ∃ t, Bound z squareBody s t (20*w+30) ∧
      Holds t (shrink (2^b) (Fixed.times v v)) ∧ t 6 = (b:Word w) ∧ t 7 = (k:Word w) := by
  obtain ⟨u,hu,uv,u6,u7⟩ := squareSpec (by omega) z s h
  obtain ⟨q,hq,qv,q6,q7⟩ := roundBlockSpec z u uv (u6.trans hs) hb hr hraw
  let a := set q 3 (wrap w 1)
  let t := gate a .sub 7 7 3
  refine ⟨t,?_,⟨qv.1,qv.2⟩,q6.trans (u6.trans hs),?_⟩
  · exact (hu.seq (hq.seq (.seq (.one q 3) (.op a .sub 7 7 3))).bound).up (by omega)
  · change alu .sub (q 7) (wrap w 1) = _
    rw [subEq,q7,u7,hk,wrapEq,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

-- The counter and shift are invariantly represented without truncation.
theorem chainSpec (z : Word w) (s : Bank w) (v : VecZ)
    (hv : Holds s (Seeds.iterate (2^b) v i)) (hs : s 6 = (b:Word w))
    (hk : s 7 = (k:Word w)) (hfit : k < 2^w) (hb : b+1 < w) (hr : R+1 < w)
    (hraw : ∀ j < i+k, let x := Seeds.iterate (2^b) v j
      Width.ShrinkFits R (Fixed.times x x) b) :
    ∃ t, Bound z chain s t ((20*w+33)*k+1) ∧
      Holds t (Seeds.iterate (2^b) v (i+k)) ∧ t 6 = (b:Word w) := by
  induction k generalizing i s with
  | zero =>
    have h0 : (s 7).val = 0 := by rw [hk,valNat hfit]
    exact ⟨s,⟨1,by simp,.stop h0⟩,hv,hs⟩
  | succ k ih =>
    have h0 : (s 7).val ≠ 0 := by rw [hk,valNat hfit]; omega
    obtain ⟨t,⟨l,hl,ht⟩,htv,ht6,ht7⟩ :=
      squareBodySpec z s hv hs hb hr (hraw i (by omega)) hk
    let r := gate t .sub 3 3 3
    have hg : Holds r (Seeds.iterate (2^b) v (i+1)) := by
      rw [Seeds.iterate,Nat.fold_succ]
      exact ⟨htv.1,htv.2⟩
    have he : i+1+k = i+(k+1) := by omega
    obtain ⟨q,⟨j,hj,hq⟩,hqv,hq6⟩ := ih (i:=i+1) r hg ht6 ht7 (by omega)
      (fun a ha => hraw a (by omega))
    rw [he] at hqv
    rw [Nat.mul_succ]
    exact ⟨q,⟨l+3+j,by omega,.more h0 ht hq⟩,hqv,hq6⟩

-- The shift for final rounding is (2*k - H), where the input H is read
-- from cell zero. All other memory is ignored.
def finish : Block := .input 0 ▷ .op .sub 6 6 0 ▷ roundBlock
def phaseChain : Block := chain ▷ finish

theorem finishSpec (s : Bank w) {v : VecZ} (hv : Holds s v)
    (hs : s 6 = (b:Word w)) (hH : H ≤ b) (hb : b+1 < w) (hr : R+1 < w)
    (hraw : Width.ShrinkFits R v (b-H)) :
    ∃ t, Does (H:Word w) finish s t 21 ∧ Holds t (shrink (2^(b-H)) v) := by
  let a := set (gate s .sub 0 0 0) 0 (H:Word w)
  let u := gate a .sub 6 6 0
  have he : u 6 = ((b-H:ℕ):Word w) := by
    change alu .sub (s 6) (H:Word w) = _
    rw [subEq,hs,Nat.cast_sub hH]
  obtain ⟨t,h,hv',_⟩ := roundBlockSpec (H:Word w) u (v:=v) ⟨hv.1,hv.2⟩ he (by omega) hr hraw
  exact ⟨t,.seq (.input s 0) (.seq (.op a .sub 6 6 0) h),hv'⟩

