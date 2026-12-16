import FastRamBias
import FastCyclicCutoff
import FastRamSquare
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


def roundBlock : Block :=
  .one 3 ▷ .op .sub 0 0 0 ▷ .op .sub 0 0 3 ▷ .op .shr 0 0 3 ▷ 
  .op .add 0 0 3 ▷ .op .shl 1 3 6 ▷ .op .add 2 6 3 ▷ .op .add 4 4 4 ▷ 
  .op .add 4 4 1 ▷ .op .add 4 4 0 ▷ .op .shr 4 4 2 ▷ .op .add 5 5 5 ▷ 
  .op .add 5 5 1 ▷ .op .add 5 5 0 ▷ .op .shr 5 5 2 ▷ .op .shr 0 0 2 ▷ 
  .op .sub 4 4 0 ▷ .op .sub 5 5 0

theorem roundBlockSpec (z : Word w) (s : Bank w) {v : VecZ} (h : Holds s v)
    (hs : s 6 = (b:Word w)) (hb : b+1 < w) (hr : R+1 < w) (hraw : Width.ShrinkFits R v b) :
    ∃ t, Does z roundBlock s t 18 ∧ Holds t (shrink (2^b) v) ∧ t 6 = s 6 ∧ t 7 = s 7 := by
  let t1 := set s 3 (wrap w 1)
  let t2 := gate t1 .sub 0 0 0
  let t3 := gate t2 .sub 0 0 3
  let t4 := gate t3 .shr 0 0 3
  let t5 := gate t4 .add 0 0 3
  let t6 := gate t5 .shl 1 3 6
  let t7 := gate t6 .add 2 6 3
  let t8 := gate t7 .add 4 4 4
  let t9 := gate t8 .add 4 4 1
  let t10 := gate t9 .add 4 4 0
  let t11 := gate t10 .shr 4 4 2
  let t12 := gate t11 .add 5 5 5
  let t13 := gate t12 .add 5 5 1
  let t14 := gate t13 .add 5 5 0
  let t15 := gate t14 .shr 5 5 2
  let t16 := gate t15 .shr 0 0 2
  let t17 := gate t16 .sub 4 4 0
  let t18 := gate t17 .sub 5 5 0
  refine ⟨t18,(.seq (.one s 3)
      (.seq (.op t1 .sub 0 0 0)
      (.seq (.op t2 .sub 0 0 3)
      (.seq (.op t3 .shr 0 0 3)
      (.seq (.op t4 .add 0 0 3)
      (.seq (.op t5 .shl 1 3 6)
      (.seq (.op t6 .add 2 6 3)
      (.seq (.op t7 .add 4 4 4)
      (.seq (.op t8 .add 4 4 1)
      (.seq (.op t9 .add 4 4 0)
      (.seq (.op t10 .shr 4 4 2)
      (.seq (.op t11 .add 5 5 5)
      (.seq (.op t12 .add 5 5 1)
      (.seq (.op t13 .add 5 5 0)
      (.seq (.op t14 .shr 5 5 2)
      (.seq (.op t15 .shr 0 0 2)
      (.seq (.op t16 .sub 4 4 0)
      (.op t17 .sub 5 5 0)))))))))))))))))),?_,rfl,rfl⟩
  have hz : alu .sub (s 0) (s 0) = 0 := Fin.ext (subSelf _)
  have he : wrap w 1 = 1 := by rw [wrapEq,Nat.cast_one]
  have hi : t5 0 = high w := by
    change alu .add (alu .shr (alu .sub (alu .sub (s 0) (s 0)) (wrap w 1)) (wrap w 1)) (wrap w 1) = _
    rw [hz,he]; rfl
  have hp : t6 1 = alu .shl 1 (s 6) := by
    change alu .shl (wrap w 1) (s 6) = _
    rw [he]
  have hd : t7 2 = alu .add (s 6) 1 := by
    change alu .add (s 6) (wrap w 1) = _
    rw [he]
  constructor
  · change alu .sub (alu .shr (alu .add (alu .add (alu .add (s 4) (s 4)) (t6 1)) (t5 0))
      (t7 2)) (alu .shr (t5 0) (t7 2)) = _
    rw [hi,hp,hd,h.1,hs]
    exact roundedEq hraw.1.num hr hb
  · change alu .sub (alu .shr (alu .add (alu .add (alu .add (s 5) (s 5)) (t6 1)) (t5 0))
      (t7 2)) (alu .shr (t5 0) (t7 2)) = _
    rw [hi,hp,hd,h.2,hs]
    exact roundedEq hraw.2.num hr hb

