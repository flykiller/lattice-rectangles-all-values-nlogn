import FastRamOps
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


def digitBody : Block :=
  .one 3 ▷ .op .band 3 1 3 ▷ .guard 3 (.op .add 2 2 0) ▷
  .op .add 0 0 0 ▷ .one 3 ▷ .op .shr 1 1 3

def multiply : Block := .op .sub 2 2 2 ▷ .loop 1 digitBody

def Kept (s t : Bank w) := t 4 = s 4 ∧ t 5 = s 5 ∧ t 6 = s 6 ∧ t 7 = s 7

theorem Kept.trans {s t v : Bank w} (h : Kept s t) (g : Kept t v) : Kept s v :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,g.2.2.2.trans h.2.2.2⟩

theorem digitPass (hw : 0 < w) (z : Word w) (s : Bank w) :
    ∃ t, Bound z digitBody s t 7 ∧ Kept s t ∧
      (t 1).val = (s 1).val / 2 ∧ t 2 + t 0 * t 1 = s 2 + s 0 * s 1 := by
  let a := set s 3 (wrap w 1)
  let b := gate a .band 3 1 3
  have hh : b 3 = alu .band (s 1) 1 := by
    change alu .band (s 1) (wrap w 1) = _
    rw [wrapEq,Nat.cast_one]
  let d := if (b 3).val = 0 then b else gate b .add 2 2 0
  have hd : Bound z (.guard 3 (.op .add 2 2 0)) b d 2 := by
    unfold d
    split
    · next h => exact ⟨1,by decide,.skip h⟩
    · next h => exact ⟨2,le_rfl,.take h (.op ..)⟩
  let e := gate d .add 0 0 0
  let f := set e 3 (wrap w 1)
  let t := gate f .shr 1 1 3
  refine ⟨t,Bound.seq (Does.one s 3).bound (Bound.seq (Does.op a .band 3 1 3).bound
    (hd.seq (Bound.seq (Does.op d .add 0 0 0).bound
      (Bound.seq (Does.one e 3).bound (Does.op f .shr 1 1 3).bound)))),?_⟩
  have hm := limb hw (s 0) (s 1) (s 2)
  rw [← hh] at hm
  have hw1 : wrap w 1 = 1 := by rw [wrapEq,Nat.cast_one]
  unfold t f e d
  split
  · next h =>
    rw [ite_eq_left h] at hm
    rw [hw1]
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,half hw _,hm⟩
  · next h =>
    rw [ite_eq_right h] at hm
    rw [hw1]
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,half hw _,hm⟩

theorem multiplyLoop (hw : 0 < w) (z : Word w) (s : Bank w) (h : (s 1).val < 2^k) :
    ∃ t, Bound z (.loop 1 digitBody) s t (10*k+1) ∧ Kept s t ∧
      t 2 = s 2 + s 0 * s 1 := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero] at h
    have hz : (s 1).val = 0 := by omega
    have he : s 1 = 0 := Fin.ext hz
    exact ⟨s,⟨1,by decide,.stop hz⟩,⟨rfl,rfl,rfl,rfl⟩,by rw [he,mul_zero,add_zero]⟩
  | succ k ih =>
    by_cases hz : (s 1).val = 0
    · have he : s 1 = 0 := Fin.ext hz
      exact ⟨s,⟨1,by omega,.stop hz⟩,⟨rfl,rfl,rfl,rfl⟩,by rw [he,mul_zero,add_zero]⟩
    obtain ⟨t,⟨j,hj,hb⟩,ht,hhalf,he⟩ := digitPass hw z s
    let r := gate t .sub 3 3 3
    have hr : (r 1).val < 2^k := by
      change (t 1).val < _
      rw [hhalf]
      rw [pow_succ] at h
      omega
    obtain ⟨v,⟨l,hl,hv⟩,hg,hres⟩ := ih r hr
    have hkeep : Kept t r := ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨v,⟨j+3+l,by omega,.more hz hb hv⟩,ht.trans (hkeep.trans hg),hres.trans he⟩

theorem multiplySpec (hw : 0 < w) (z : Word w) (s : Bank w) :
    ∃ t, Bound z multiply s t (10*w+2) ∧ Kept s t ∧ t 2 = s 0 * s 1 := by
  let a := gate s .sub 2 2 2
  obtain ⟨t,hb,ht,he⟩ := multiplyLoop hw z a (a 1).isLt
  have hz : a 2 = 0 := Fin.ext (clear s 2)
  rw [hz,zero_add] at he
  refine ⟨t,?_,(show Kept s a from ⟨rfl,rfl,rfl,rfl⟩).trans ht,he⟩
  exact ((Does.op s .sub 2 2 2).bound.seq hb).up (by omega)

