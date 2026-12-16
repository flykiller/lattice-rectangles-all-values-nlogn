import FastRamPi
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


-- In the row expressions the phase index is t or n-t, including n.
def reduceIndex : Block := .op .lt 3 0 1 ▷ .op .sub 0 0 1 ▷ .guard 3 (.op .add 0 0 1)
def angleProduct : Block :=
  reduceIndex ▷ .op .add 0 0 0 ▷ .op .bor 6 1 1 ▷ .op .bor 1 5 5 ▷ multiply ▷ stepCount

theorem reduceSpec (z : Word w) (s : Bank w) (h0 : s 0 = (i:Word w)) (h1 : s 1 = (n:Word w))
    (hi : i ≤ n) (hn : 0 < n) (hf : n < 2^w) :
    ∃ t, Bound z reduceIndex s t 4 ∧ t 0 = ((i%n:ℕ):Word w) ∧ t 1 = (n:Word w) ∧ t 5 = s 5 := by
  let a := gate s .lt 3 0 1
  let b := gate a .sub 0 0 1
  have hb : (b 3).val = if i < n then 1 else 0 := by
    change (alu .lt (s 0) (s 1)).val = _
    simp only [alu,wrap,h0,h1,valNat (hi.trans_lt hf),valNat hf]
    split <;> exact Nat.mod_eq_of_lt (by omega)
  rcases hi.eq_or_lt with he|hl
  · rw [ite_eq_right (by omega)] at hb
    refine ⟨b,⟨3,by decide,.seq (.op ..) (.seq (.op ..) (.skip hb))⟩,?_,h1,rfl⟩
    change alu .sub (s 0) (s 1) = _
    rw [subEq,h0,h1,he,sub_self,Nat.mod_self,Nat.cast_zero]
  · rw [ite_eq_left hl] at hb
    let t := gate b .add 0 0 1
    have hg : Does z (.guard 3 (.op .add 0 0 1)) b t 2 := .take (by omega) (.op ..)
    refine ⟨t,⟨4,le_rfl,.seq (.op ..) (.seq (.op ..) hg)⟩,?_,h1,rfl⟩
    change alu .add (alu .sub (s 0) (s 1)) (s 1) = _
    rw [addEq,subEq,sub_add_cancel,h0,Nat.mod_eq_of_lt hl]

theorem angleProductSpec (s : Bank w) (h0 : s 0 = (i:Word w)) (h1 : s 1 = (n:Word w))
    (h5 : s 5 = (Seeds.common H:Word w)) (hi : i ≤ n) (hn : 0 < n) (hf : n < 2^w) :
    ∃ t, Bound (H:Word w) angleProduct s t (10*w+22) ∧
      t 2 = (Seeds.common H:Word w) * ((2*(i%n):ℕ):Word w) ∧
      t 3 = ((10:ℕ):Word w) ∧ t 4 = (Seeds.steps H:Word w) ∧ t 6 = (n:Word w) := by
  have hw : 0 < w := by by_contra! h; rw [show w=0 by omega,pow_zero] at hf; omega
  obtain ⟨a,ha,a0,a1,a5⟩ := reduceSpec (H:Word w) s h0 h1 hi hn hf
  let b := gate a .add 0 0 0
  let c := gate b .bor 6 1 1
  let d := gate c .bor 1 5 5
  obtain ⟨r,hr,hk,he⟩ := multiplySpec hw (H:Word w) d
  obtain ⟨t,ht,hs,h2,h3,h4⟩ := stepCountSpec r H
  refine ⟨t,?_,?_,h3,h4,?_⟩
  · exact (ha.seq ((Does.op a .add 0 0 0).bound.seq ((Does.op b .bor 6 1 1).bound.seq
      ((Does.op c .bor 1 5 5).bound.seq (hr.seq ht.bound))))).up (by omega)
  · rw [h2,he]
    change alu .add (a 0) (a 0) * alu .bor (a 5) (a 5) = _
    rw [addEq,copyEq,a0,a5,h5,Nat.cast_mul,Nat.cast_ofNat,two_mul,mul_comm]
  · rw [hs.2.1,hk.2.2.1]
    change alu .bor (a 1) (a 1) = _
    rw [copyEq,a1]

