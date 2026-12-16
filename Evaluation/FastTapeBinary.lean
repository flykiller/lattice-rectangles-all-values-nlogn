import FastTapeProduct
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

variable {s : Bank w} {M : Mem w} {x y : VecZ}
def merge (a : ℕ) :=
  Part.get a 0 ⋄ .get (a+1) 1 ⋄ .cpu (.op .add 4 0 4 ▷ .op .add 5 1 5)

theorem mergeSpec (hw : 1800 ≤ w) (hx : Saved M a x) (hy : Holds s y) :
    ∃ t, Run (merge a) s M t M ∧ Holds t (x+y) := by
  let u := load s a 0 (M a)
  let v := load u (a+1) 1 (M (a+1))
  let p := gate v .add 4 0 4
  let t := gate p .add 5 1 5
  have ht := quotaLo hw
  refine ⟨t,.seq (.get ..) (.seq (.get ..) (.cpu (((Does.op v .add 4 0 4).bound.seq
    (Does.op p .add 5 1 5).bound).up (by omega)))),?_,?_⟩
  · change alu .add (M a) (s 4) = Int.cast (x.1+y.1)
    rw [addEq,hx.1,hy.1,Int.cast_add]
  · change alu .add (M (a+1)) (s 5) = Int.cast (x.2+y.2)
    rw [addEq,hx.2,hy.2,Int.cast_add]

def finish (a : ℕ) := Part.get a 6 ⋄ .cpu roundBlock

theorem finishSpec (h : Holds s x) (hs : M a = (b:Word w)) (hb : b+1 < w)
    (hr : R+1 < w) (hw : 1800 ≤ w) (hraw : Width.ShrinkFits R x b) :
    ∃ t, Run (finish a) s M t M ∧ Holds t (shrink (2^b) x) := by
  let u := load s a 6 (M a)
  have he : Holds u x := ⟨h.1,h.2⟩
  obtain ⟨t,ht,hy,_⟩ := roundBlockSpec (M 0) u he (show u 6 = (b:Word w) from hs) hb hr hraw
  have := quotaLo hw
  exact ⟨t,.seq (.get ..) (.cpu (ht.bound.up (by omega))),hy⟩

def minus : Part := .cpu (.op .sub 0 0 0 ▷ .op .sub 4 0 4 ▷ .op .sub 5 0 5)
theorem minusSpec (M : Mem w) (hw : 1800 ≤ w) (h : Holds s x) :
    ∃ t, Run minus s M t M ∧ Holds t (-x.1,-x.2) := by
  let u := gate s .sub 0 0 0
  let v := gate u .sub 4 0 4
  let t := gate v .sub 5 0 5
  have := quotaLo hw
  refine ⟨t,.cpu (((Does.op s .sub 0 0 0).bound.seq ((Does.op u .sub 4 0 4).bound.seq
    (Does.op v .sub 5 0 5).bound)).up (by omega)),?_,?_⟩
  · change alu .sub (alu .sub (s 0) (s 0)) (s 4) = Int.cast (-x.1)
    rw [subEq,subEq,sub_self,zero_sub,h.1,Int.cast_neg]
  · change alu .sub (alu .sub (s 0) (s 0)) (s 5) = Int.cast (-x.2)
    rw [subEq,subEq,sub_self,zero_sub,h.2,Int.cast_neg]

