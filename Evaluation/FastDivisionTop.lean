import FastDivisionAccess

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b off a N i k : ℕ} {s : Bank w} {M : Mem w}

def lengthLoop : Code := .loop 0 readLength

theorem lengthLoopSpec (hr : AuxRoom m N b w) (hu : AuxData N b M) (hs : Registers N b s)
    (hb : (s 4).val = tableSpace N) (hx : 0 < (s 0).val) (hk : (s 0).val < radix b^k) :
    ∃ t j, Run m lengthLoop s M t M j ∧ j ≤ 9*k+1 ∧ Registers N b t ∧
      (t 4).val = tableSpace N ∧ t 2 = s 1 + (bitLength (s 0).val:Word w) := by
  induction k generalizing s with
  | zero => rw [pow_zero] at hk; omega
  | succ k ih =>
    obtain ⟨t,ht,hts,htb,htx,ht1,ht2⟩ := readLengthSpec hr hu hs hb
    let r := gate t .sub 3 3 3
    have hrx : (r 0).val = (s 0).val / radix b := htx
    have hry : Registers N b r := ⟨hts.shift,hts.mask,hts.base⟩
    have hp : 0 < radix b := by unfold radix; positivity
    by_cases h : (r 0).val = 0
    · have hq : (s 0).val < radix b :=
        (Nat.div_lt_iff_lt_mul hp).mp (show (s 0).val / radix b < 1 by omega)
          |>.trans_eq (one_mul _)
      refine ⟨r,10,.more hx.ne' ht (.stop h),by omega,hry,htb,?_⟩
      rw [Nat.mod_eq_of_lt hq] at ht2
      exact ht2
    · have hq : (r 0).val < radix b^k := by
        rw [hrx,Nat.div_lt_iff_lt_mul hp,← pow_succ]
        exact hk
      obtain ⟨u,j,hj,hc,hus,hub,hu2⟩ := ih hry htb (Nat.pos_of_ne_zero h) hq
      refine ⟨u,_,.more hx.ne' ht hj,by omega,hus,hub,?_⟩
      have hr1 : r 1 = s 1 + (b:Word w) := ht1
      rw [hu2,hr1,hrx,bitLengthHigh (show 0 < (s 0).val / radix b by omega),
        Nat.cast_add,add_assoc]

def findTop : Code :=
  .cpu (auxBase ▷ .op .sub 1 1 1) ⋆ₘ lengthLoop ⋆ₘ .cpu (.one 3 ▷ .op .sub 2 2 3)

theorem findTopLen : findTop.len = 16 := by decide

theorem findTopSpec (hr : AuxRoom m N b w) (hu : AuxData N b M) (hs : Registers N b s)
    (hx : 0 < (s 0).val) (hw : w ≤ b*count a) :
    ∃ t j, Run m findTop s M t M j ∧ j ≤ 9*count a+8 ∧ Registers N b t ∧
      (t 4).val = tableSpace N ∧ t 2 = (Nat.log 2 (s 0).val:Word w) := by
  obtain ⟨hc,hs',hb,he,_⟩ := auxBaseSpec hr hs (M 0)
  let r := gate (atAux s) .sub 1 1 1
  have hr0 : r 0 = s 0 := he
  have hr1 : r 1 = 0 := by
    change alu .sub (atAux s 1) (atAux s 1) = _
    rw [subEq,sub_self]
  have hi : (r 0).val < radix b^count a := by
    rw [radix,← pow_mul]
    exact (r 0).isLt.trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hg : Registers N b r := ⟨hs'.shift,hs'.mask,hs'.base⟩
  obtain ⟨t,j,hj,hk,ht,hb',hv⟩ := lengthLoopSpec hr hu hg hb (by rw [hr0]; exact hx) hi
  let v := gate (set t 3 (wrap w 1)) .sub 2 2 3
  have hc' : Run m (.cpu (auxBase ▷ .op .sub 1 1 1)) s M r M 5 :=
    .cpu (.seq hc (.op ..))
  have hv' : Run m (.cpu (.one 3 ▷ .op .sub 2 2 3)) t M v M 2 :=
    .cpu (.seq (.one ..) (.op ..))
  refine ⟨v,_,.seq hc' (.seq hj hv'),by omega,⟨ht.shift,ht.mask,ht.base⟩,hb',?_⟩
  change alu .sub (t 2) (wrap w 1) = _
  rw [subEq,hv,hr0,hr1,zero_add,bitsOfPos hx,wrapEq,Nat.cast_add,add_sub_cancel_right]


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
