import FastTapeGenBase
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

variable {X : Type} {E : Env X} {f g : X → ℕ} {d e : ℕ}

theorem binary {h : X → ℕ} (u : Block) (hf : Calc E f) (hg : Calc E g) (hh : Size E h)
    (op : ∀ (x : X) {w : ℕ}, 1800 ≤ w → f x < 2^w → g x < 2^w →
      ∀ (z : Word w) (s : Bank w), s 5 = (f x:Word w) → s 4 = (g x:Word w) →
      ∃ t, Bound z u s t (quota w) ∧ t 4 = (h x:Word w)) : Calc E h := by
  refine ⟨hh,?_⟩
  intro d hd
  obtain ⟨p,i,hp⟩ := hf.build d hd
  obtain ⟨q,j,hq⟩ := hg.build (d+1) (by omega)
  obtain ⟨a,ha⟩ := hf.size.small
  obtain ⟨b,hb⟩ := hg.size.small
  refine ⟨p ⋄ .save d 4 ⋄ q ⋄ .get d 5 ⋄ .cpu u,i+j+a+b,?_⟩
  intro x w hw he s M hm
  simp only [add_mul] at he
  obtain ⟨t,L,ht,hl,h4⟩ := hp x hw (by omega) s M hm
  let r := point t d
  let D := Function.update L d (r 4)
  have hk : Low M D d := by
    intro k h
    rw [show D k = L k from Function.update_of_ne (by omega) _ _,hl _ h]
  obtain ⟨v,A,hv,hA,hv4⟩ := hq x hw (by omega) r D (hm.transfer hk hd)
  let l := load v d 5 (A d)
  have hl5 : l 5 = (f x:Word w) := by
    change A d = _
    rw [hA _ (by omega),show D d = r 4 from Function.update_self ..]
    exact h4
  obtain ⟨y,hy,hy'⟩ := op x hw (ha x w (by omega)) (hb x w (by omega)) (A 0) l hl5 hv4
  exact ⟨y,A,ht.seq (.seq (.save ..) (hv.seq (.seq (.get ..) (.cpu hy)))),
    hk.trans (hA.down (by omega)),hy'⟩

theorem Calc.add (hf : Calc E f) (hg : Calc E g) : Calc E (fun x => f x+g x) := by
  refine binary (.op .add 4 5 4) hf hg (hf.size.plus hg.size) ?_
  intro x w hw _ _ z s h5 h4
  have := quotaLo hw
  refine ⟨_,(Does.op s .add 4 5 4).bound.up (by omega),?_⟩
  change alu .add (s 5) (s 4) = _
  rw [h5,h4,addEq,Nat.cast_add]

theorem Calc.mul (hf : Calc E f) (hg : Calc E g) : Calc E (fun x => f x*g x) := by
  refine binary (.op .bor 0 5 5 ▷ .op .bor 1 4 4 ▷ multiply ▷ .op .bor 4 2 2) hf hg
    (hf.size.times hg.size) ?_
  intro x w hw _ _ z s h5 h4
  let a := gate s .bor 0 5 5
  let b := gate a .bor 1 4 4
  obtain ⟨t,ht,_,he⟩ := multiplySpec (by omega : 0 < w) z b
  have := quotaLo hw
  refine ⟨gate t .bor 4 2 2,((Does.op s .bor 0 5 5).bound.seq ((Does.op a .bor 1 4 4).bound.seq
    (ht.seq (Does.op t .bor 4 2 2).bound))).up (by omega),?_⟩
  change t 2 = alu .bor (s 5) (s 5) * alu .bor (s 4) (s 4) at he
  change alu .bor (t 2) (t 2) = _
  rw [copyEq,he,copyEq,copyEq,h5,h4,Nat.cast_mul]

theorem Calc.sub (hf : Calc E f) (hg : Calc E g) : Calc E (fun x => f x-g x) := by
  obtain ⟨c,hc⟩ := hf.size
  refine binary (.op .lt 0 5 4 ▷ .op .sub 4 5 4 ▷ .guard 0 (.op .sub 4 4 4)) hf hg
    ⟨c,fun x => (Nat.sub_le _ _).trans (hc x)⟩ ?_
  intro x w hw h1 h2 z s h5 h4
  let a := gate s .lt 0 5 4
  let b := gate a .sub 4 5 4
  have he : (b 0).val = if f x < g x then 1 else 0 := by
    change (alu .lt (s 5) (s 4)).val = _
    rw [Width.ltVal (by omega),h5,h4,valNat h1,valNat h2]
  have := quotaLo hw
  have h := (Does.op (z:=z) s .lt 0 5 4).bound
  by_cases hl : f x < g x
  · rw [ite_eq_left hl] at he
    refine ⟨gate b .sub 4 4 4,(h.seq ((Does.op a .sub 4 5 4).bound.seq
      (Does.take (show (b 0).val ≠ 0 by omega) (Does.op b .sub 4 4 4)).bound)).up (by omega),?_⟩
    change alu .sub (b 4) (b 4) = _
    rw [subEq,sub_self,Nat.sub_eq_zero_of_le hl.le,Nat.cast_zero]
  · rw [ite_eq_right hl] at he
    refine ⟨b,(h.seq ((Does.op a .sub 4 5 4).bound.seq
      (Does.skip (u:=.op .sub 4 4 4) he).bound)).up (by omega),?_⟩
    change alu .sub (s 5) (s 4) = _
    rw [subEq,h5,h4,Nat.cast_sub (le_of_not_gt hl)]

