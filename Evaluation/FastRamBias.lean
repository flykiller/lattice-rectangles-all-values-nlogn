import FastFieldCore
import FastRamProduct
import FastRamOps
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


theorem shiftSigned {x : ℤ} (hx : 0 ≤ x) (hg : x < (2:ℤ)^w) (hb : b < w) :
    alu .shr (x:Word w) (b:Word w) = ((x / (2:ℤ)^b:ℤ):Word w) := by
  let v := alu .shr (x:Word w) (b:Word w)
  have hv : (v.val:ℤ) = x / (2:ℤ)^b := by
    unfold v
    rw [shift,valNat (hb.trans Nat.lt_two_pow_self),Int.natCast_ediv,
      valSigned hx hg,Nat.cast_pow,Nat.cast_ofNat]
  rw [← hv,Int.cast_natCast,castVal]

def biased (x d : Word w) : Word w :=
  alu .sub (alu .shr (alu .add x (high w)) d) (alu .shr (high w) d)

theorem biasedEq {x : ℤ} (hx : |x| < (2:ℤ)^(w-1)) (hb : b < w) :
    biased (x:Word w) (b:Word w) = ((x / (2:ℤ)^b:ℤ):Word w) := by
  have h2 : (2:ℤ)^w = (2:ℤ)^(w-1)*2 := by
    conv => lhs; rw [show w=w-1+1 by omega,pow_succ]
  have ht := abs_lt.mp hx
  have hp : 0 < (2:ℤ)^(w-1) := by positivity
  have hi : high w = Int.cast ((2:ℤ)^(w-1)) := by rw [highEq (by omega)]; push_cast; rfl
  rw [biased,hi,addEq,← Int.cast_add,shiftSigned (by omega) (by omega) hb,
    shiftSigned (by omega) (by omega) hb,subEq,← Int.cast_sub]
  have he : (2:ℤ)^(w-1) = (2:ℤ)^(w-1-b)*2^b := by rw [← pow_add]; congr 1; omega
  rw [he,Int.add_mul_ediv_right _ _ (by positivity),Int.mul_ediv_cancel _ (by positivity),
    add_sub_cancel_right]

def roundedWord (x shiftBy : Word w) :=
  biased (alu .add (alu .add x x) (alu .shl 1 shiftBy)) (alu .add shiftBy 1)

theorem roundedEq {x : ℤ} (hx : Width.Small R (2*x+2^b)) (hr : R+1 < w)
    (hb : b+1 < w) :
    roundedWord (x:Word w) (b:Word w) = ((Fixed.nearest x (2^b)):Word w) := by
  have hh : |2*x+2^b| < (2:ℤ)^(w-1) :=
    lt_of_le_of_lt hx (pow_lt_pow_right₀ (by decide) (by omega))
  have he := biasedEq hh hb
  rw [Fixed.nearest,show (2:ℤ)*2^b = (2:ℤ)^(b+1) by ring]
  rw [roundedWord,power (by omega),addEq,addEq,addEq]
  push_cast at he
  rw [two_mul] at he
  exact he

