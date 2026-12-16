import FastTapeTotal
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

def countBody : Block := .one 3 ▷ .op .shr 4 4 3 ▷ .op .add 5 5 3
def countLoop := Block.loop 4 countBody

theorem countSpec (s : Bank w) (z : Word w) (hw : 0 < w) (hk : (s 4).val < 2^k) :
    ∃ t, Bound z countLoop s t (6*k+1) ∧ t 5 = s 5 + ↑(Nat.clog 2 ((s 4).val+1)) := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero] at hk
    have hz : (s 4).val = 0 := by omega
    exact ⟨s,⟨1,by decide,.stop hz⟩,by simp [hz,Nat.clog_one_right]⟩
  | succ k ih =>
    by_cases hz : (s 4).val = 0
    · exact ⟨s,⟨1,by omega,.stop hz⟩,by simp [hz,Nat.clog_one_right]⟩
    let a := set s 3 (wrap w 1)
    let b := gate a .shr 4 4 3
    let c := gate b .add 5 5 3
    let r := gate c .sub 3 3 3
    have hb : (r 4).val = (s 4).val / 2 := by
      change (alu .shr (s 4) (wrap w 1)).val = _
      rw [wrapEq,Nat.cast_one,half hw]
    have hc : r 5 = s 5+1 := by
      change alu .add (s 5) (wrap w 1) = _
      rw [wrapEq,Nat.cast_one,addEq]
    rw [pow_succ] at hk
    obtain ⟨t,⟨l,hl,h⟩,he⟩ := ih r (by omega)
    have hbody : Does z countBody s c (1+(1+1)) :=
      .seq (.one ..) (.seq (.op ..) (.op ..))
    refine ⟨t,⟨_,?_,.more hz hbody h⟩,?_⟩
    · omega
    · rw [he,hb,hc,Nat.clog_of_two_le (by decide : 1 < 2) (by omega : 2 ≤ (s 4).val+1)]
      rw [show ((s 4).val+1+2-1)/2 = (s 4).val/2+1 by omega,Nat.cast_add,Nat.cast_one]
      abel

def logOp : Block :=
  .op .sub 5 5 5 ▷ .guard 4 (.one 3 ▷ .op .sub 4 4 3) ▷ countLoop ▷ .op .bor 4 5 5

theorem logSpec (s : Bank w) (z : Word w) (hw : 1800 ≤ w) :
    ∃ t, Bound z logOp s t (quota w) ∧ t 4 = ↑(Nat.clog 2 (s 4).val) := by
  let a := gate s .sub 5 5 5
  let u := set a 3 (wrap w 1)
  let b := if (s 4).val = 0 then a else gate u .sub 4 4 3
  have hb : Bound z (.guard 4 (.one 3 ▷ .op .sub 4 4 3)) a b 3 := by
    unfold b
    split
    · next h => exact ⟨1,by decide,.skip h⟩
    · next h => exact ⟨1+(1+1),le_rfl,.take h (.seq (.one ..) (.op ..))⟩
  obtain ⟨t,ht,he⟩ := countSpec b z (by omega) (b 4).isLt
  have hq := quotaLo hw
  refine ⟨gate t .bor 4 5 5,((Does.op s .sub 5 5 5).bound.seq (hb.seq
    (ht.seq (Does.op t .bor 4 5 5).bound))).up (by omega),?_⟩
  have h5 : b 5 = 0 := by unfold b; split <;> exact Fin.ext (clear s 5)
  change alu .bor (t 5) (t 5) = _
  rw [copyEq,he,h5,zero_add]
  unfold b
  split
  · next h =>
    change (↑(Nat.clog 2 ((s 4).val+1)):Word w) = _
    simp [h,Nat.clog_one_right]
  · next h =>
    have hv : (gate u .sub 4 4 3 4).val = (s 4).val-1 := by
      change (alu .sub (s 4) (wrap w 1)).val = _
      rw [wrapEq,Nat.cast_one,subEq,Fin.val_sub,oneVal (by omega)]
      have := (s 4).isLt
      rw [show 2^w-1+(s 4).val = ((s 4).val-1)+2^w by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [hv,Nat.sub_add_cancel (by omega)]

