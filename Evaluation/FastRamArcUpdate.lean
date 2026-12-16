import FastRamTerms
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


open Seeds (arc)
attribute [local irreducible] K D den
def withSign : Block :=
  arcCount ▷ .op .sub 4 4 6 ▷ .one 3 ▷ .op .band 3 4 3 ▷
  .guard 3 (.op .sub 0 0 0 ▷ .op .sub 2 0 2)

theorem signedTerm (s : Bank w) (hw : 7*K H+4 < w)
    (hj : j ≤ K H) (h6 : s 6 = ((K H-j:ℕ):Word w)) :
    ∃ t, Bound (H:Word w) withSign s t 20 ∧ Saved s t ∧
      t 2 = (-1:Word w)^j*s 2 := by
  obtain ⟨u,h,hs,h2,h4⟩ := arcCountSpec s H
  rw [← K] at h4
  let a := gate u .sub 4 4 6
  let b := set a 3 (wrap w 1)
  let c := gate b .band 3 4 3
  have hc : (c 3).val = j%2 := by
    have ha : a 4 = (j:Word w) := by
      change alu .sub (u 4) (u 6) = _
      change u 4 = (K H:Word w) at h4
      rw [subEq,h4,hs.2.1,h6,Nat.cast_sub hj,sub_sub_cancel]
    change (alu .band (a 4) (wrap w 1)).val = _
    rw [ha,wrapEq,Nat.cast_one,low (by omega),valNat ((show j < w by omega).trans Nat.lt_two_pow_self)]
  let g : Block := .op .sub 0 0 0 ▷ .op .sub 2 0 2
  have he : (-1:Word w)^j = (-1:Word w)^(j%2) := by
    conv => lhs; rhs; rw [← Nat.mod_add_div j 2]
    rw [pow_add,pow_mul,neg_one_sq,one_pow,mul_one]
  by_cases hj0 : j%2 = 0
  · have hg : Bound (H:Word w) (.guard 3 g) c c 3 := ⟨1,by decide,.skip (hc.trans hj0)⟩
    refine ⟨c,h.bound.seq ((Does.op u .sub 4 4 6).bound.seq
      ((Does.one a 3).bound.seq ((Does.op b .band 3 4 3).bound.seq hg))),hs,?_⟩
    rw [he,hj0,pow_zero,one_mul]; exact h2
  · let d := gate c .sub 0 0 0
    let t := gate d .sub 2 0 2
    have hg : Does (H:Word w) (.guard 3 g) c t 3 := .take (by omega) (.seq (.op ..) (.op ..))
    refine ⟨t,⟨20,le_rfl,.seq h (.seq (.op ..) (.seq (.one ..) (.seq (.op ..) hg)))⟩,hs,?_⟩
    change alu .sub (alu .sub (c 0) (c 0)) (u 2) = _
    rw [subEq,subEq,sub_self,zero_sub,h2,he,show j%2=1 by omega,pow_one,neg_one_mul]

def progress (b : ℕ) : Block :=
  .op .add 5 5 2 ▷ .one 3 ▷ .op .sub 6 6 3 ▷
  .op .add 0 7 7 ▷ .op .add 0 0 0 ▷
  if b = 2 then .op .bor 7 0 0 else .op .add 0 0 0 ▷ .op .add 7 0 7

theorem progressSpec (z : Word w) (s : Bank w) (hb : 2 ≤ b) (hu : b ≤ 3) :
    ∃ t, Bound z (progress b) s t 7 ∧ t 5 = s 5 + s 2 ∧ t 6 = s 6 - 1 ∧
      t 7 = s 7 * (b:Word w) * (b:Word w) := by
  let a := gate s .add 5 5 2
  let c := set a 3 (wrap w 1)
  let d := gate c .sub 6 6 3
  let e := gate d .add 0 7 7
  let f := gate e .add 0 0 0
  have hd : d 6 = s 6 - 1 := by
    change alu .sub (s 6) (wrap w 1) = _
    rw [subEq,wrapEq,Nat.cast_one]
  have hf : f 0 = 4*s 7 := by
    change alu .add (alu .add (s 7) (s 7)) (alu .add (s 7) (s 7)) = _
    rw [addEq,addEq]; ring
  rcases (show b = 2 ∨ b = 3 by omega) with rfl|rfl
  · refine ⟨gate f .bor 7 0 0,⟨6,by decide,.seq (.op ..) (.seq (.one ..) (.seq (.op ..)
      (.seq (.op ..) (.seq (.op ..) (.op ..)))))⟩,rfl,hd,?_⟩
    change alu .bor (f 0) (f 0) = _
    rw [copyEq,hf]; push_cast; ring
  · let g := gate f .add 0 0 0
    refine ⟨gate g .add 7 0 7,⟨7,le_rfl,.seq (.op ..) (.seq (.one ..) (.seq (.op ..)
      (.seq (.op ..) (.seq (.op ..) (.seq (.op ..) (.op ..))))))⟩,rfl,hd,?_⟩
    change alu .add (alu .add (f 0) (f 0)) (s 7) = _
    rw [addEq,addEq,hf]; push_cast; ring


