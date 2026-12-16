import FastTapeAccess
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

variable {s : Bank w} {M : Mem w}
def term (a : ℕ) (r : Reg) := Part.get a 0 ⋄ .cpu (.op .bor 1 r r ▷ multiply)

theorem termSpec (hw : 1800 ≤ w) (M : Mem w) (s : Bank w) (a : ℕ) (r : Reg) (hr : 4 ≤ r.val) :
    ∃ t, Run (term a r) s M t M ∧ Kept s t ∧ t 2 = M a * s r := by
  let u := load s a 0 (M a)
  let v := gate u .bor 1 r r
  obtain ⟨t,hb,hk,he⟩ := multiplySpec (by omega : 0 < w) (M 0) v
  have hh : u r = s r := by
    have h0 : r ≠ 0 := by intro h; subst r; revert hr; decide
    have h2 : r ≠ 2 := by intro h; subst r; revert hr; decide
    have h3 : r ≠ 3 := by intro h; subst r; revert hr; decide
    simp [u,load,point,set,h0,h2,h3]
  change t 2 = M a * alu .bor (u r) (u r) at he
  rw [copyEq,hh] at he
  have hq := quotaLo hw
  exact ⟨t,.seq (.get ..) (.cpu (((Does.op u .bor 1 r r).bound.seq hb).up (by omega))),
    (show Kept s v from ⟨rfl,rfl,rfl,rfl⟩).trans hk,he⟩

def combine (a : ℕ) :=
  term a 4 ⋄ .cpu (.op .bor 6 2 2) ⋄ term (a+1) 5 ⋄ .cpu (.op .sub 6 6 2) ⋄
  term a 5 ⋄ .cpu (.op .bor 7 2 2) ⋄ term (a+1) 4 ⋄ .cpu (.op .add 5 7 2 ▷ .op .bor 4 6 6)

def Saved (M : Mem w) (a : ℕ) (x : VecZ) :=
  M a = (x.1:Word w) ∧ M (a+1) = (x.2:Word w)

theorem combineSpec {x y : VecZ} (hw : 1800 ≤ w) (hx : Saved M a x) (hy : Holds s y) :
    ∃ t, Run (combine a) s M t M ∧ Holds t (Fixed.times x y) := by
  obtain ⟨u,hu,ku,eu⟩ := termSpec hw M s a 4 (by decide)
  let f := gate u .bor 6 2 2
  obtain ⟨v,hv,kv,ev⟩ := termSpec hw M f (a+1) 5 (by decide)
  let g := gate v .sub 6 6 2
  obtain ⟨p,hp,kp,ep⟩ := termSpec hw M g a 5 (by decide)
  let l := gate p .bor 7 2 2
  obtain ⟨q,hq,kq,eq⟩ := termSpec hw M l (a+1) 4 (by decide)
  let r := gate q .add 5 7 2
  let t := gate r .bor 4 6 6
  have ht := quotaLo hw
  have h1 : 1 ≤ quota w := by omega
  have h2 : 1+1 ≤ quota w := by omega
  refine ⟨t,hu.seq ((Run.cpu ((Does.op u .bor 6 2 2).bound.up h1)).seq
    (hv.seq ((Run.cpu ((Does.op v .sub 6 6 2).bound.up h1)).seq
    (hp.seq ((Run.cpu ((Does.op p .bor 7 2 2).bound.up h1)).seq
    (hq.seq (.cpu (((Does.op q .add 5 7 2).bound.seq
      (Does.op r .bor 4 6 6).bound).up h2)))))))),?_⟩
  have e5 : f 5 = (y.2:Word w) := ku.2.1.trans hy.2
  have e5' : g 5 = (y.2:Word w) := kv.2.1.trans e5
  have e4 : l 4 = (y.1:Word w) := kp.1.trans (kv.1.trans (ku.1.trans hy.1))
  have e6 : q 6 = alu .sub (alu .bor (u 2) (u 2)) (v 2) := by
    rw [kq.2.2.1,show l 6 = p 6 by rfl,kp.2.2.1]
    change alu .sub (v 6) (v 2) = _
    rw [kv.2.2.1]; rfl
  have e7 : q 7 = alu .bor (p 2) (p 2) := kq.2.2.2
  constructor
  · change alu .bor (q 6) (q 6) = Int.cast (x.1*y.1-x.2*y.2)
    rw [copyEq,e6,subEq,copyEq,eu,ev,hx.1,hx.2,hy.1,e5,Int.cast_sub,Int.cast_mul,Int.cast_mul]
  · change alu .add (q 7) (q 2) = Int.cast (x.1*y.2+x.2*y.1)
    rw [addEq,e7,copyEq,ep,eq,hx.1,hx.2,e5',e4,Int.cast_add,Int.cast_mul,Int.cast_mul]

