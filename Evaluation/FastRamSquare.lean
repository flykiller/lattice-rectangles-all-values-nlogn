import FastCyclicCutoff
import FastRamMultiply
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


def squareBlock : Block :=
  .op .bor 0 4 4 ▷ .op .bor 1 5 5 ▷ multiply ▷
  .op .add 0 4 5 ▷ .op .sub 1 4 5 ▷ .op .add 5 2 2 ▷ multiply ▷ .op .bor 4 2 2

def Holds (s : Bank w) (v : VecZ) := s 4 = (v.1:Word w) ∧ s 5 = (v.2:Word w)

theorem copyEq (x : Word w) : alu .bor x x = x := by
  apply Fin.ext
  simp [alu,wrap,Nat.mod_eq_of_lt x.isLt]

theorem squareSpec (hw : 0 < w) (z : Word w) (s : Bank w) {v : VecZ} (h : Holds s v) :
    ∃ t, Bound z squareBlock s t (20*w+10) ∧
      Holds t (Fixed.times v v) ∧ t 6 = s 6 ∧ t 7 = s 7 := by
  let a := gate s .bor 0 4 4
  let b := gate a .bor 1 5 5
  obtain ⟨c,hc,ck,ce⟩ := multiplySpec hw z b
  let d := gate c .add 0 4 5
  let e := gate d .sub 1 4 5
  let f := gate e .add 5 2 2
  obtain ⟨g,hg,gk,ge⟩ := multiplySpec hw z f
  let t := gate g .bor 4 2 2
  refine ⟨t,?_,?_,gk.2.2.1.trans ck.2.2.1,gk.2.2.2.trans ck.2.2.2⟩
  · exact ((Does.op s .bor 0 4 4).bound.seq ((Does.op a .bor 1 5 5).bound.seq
      (hc.seq ((Does.op c .add 0 4 5).bound.seq ((Does.op d .sub 1 4 5).bound.seq
        ((Does.op e .add 5 2 2).bound.seq (hg.seq (Does.op g .bor 4 2 2).bound))))))).up (by omega)
  · have h4 : c 4 = (v.1:Word w) := ck.1.trans h.1
    have h5 : c 5 = (v.2:Word w) := ck.2.1.trans h.2
    change c 2 = alu .bor (s 4) (s 4) * alu .bor (s 5) (s 5) at ce
    rw [copyEq,copyEq,h.1,h.2] at ce
    change g 2 = alu .add (c 4) (c 5) * alu .sub (c 4) (c 5) at ge
    rw [addEq,subEq,h4,h5] at ge
    constructor
    · change alu .bor (g 2) (g 2) = Int.cast (v.1*v.1-v.2*v.2)
      rw [copyEq,ge,Int.cast_sub,Int.cast_mul,Int.cast_mul]
      ring
    · change g 5 = Int.cast (v.1*v.2+v.2*v.1)
      have hi : g 5 = alu .add (c 2) (c 2) := gk.2.1
      rw [hi,addEq,ce,Int.cast_add,Int.cast_mul,Int.cast_mul]
      ring

