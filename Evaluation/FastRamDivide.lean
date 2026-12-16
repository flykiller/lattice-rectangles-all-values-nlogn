import FastRamBias
import FastCyclicCutoff
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


variable {d : ℕ}

-- Subtract the trial divisor and restore it if the comparison failed.
-- Tentative arithmetic wraps, the corrected remainder never does.
def trial : Block :=
  .op .lt 3 0 1 ▷ .op .sub 0 0 1 ▷ .op .add 2 2 4 ▷
  .guard 3 (.op .add 0 0 1 ▷ .op .sub 2 2 4)

def divBody : Block :=
  trial ▷ .one 3 ▷ .op .shr 1 1 3 ▷ .op .shr 4 4 3

def division : Block := .loop 4 divBody

def Saved (s t : Bank w) := t 5 = s 5 ∧ t 6 = s 6 ∧ t 7 = s 7

theorem Saved.trans {s t v : Bank w} (h : Saved s t) (g : Saved t v) : Saved s v :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.trans h.2.2⟩

theorem trialSpec (hw : 0 < w) (z : Word w) (s : Bank w) (hd : 0 < d)
    (hy : (s 1).val = d*(s 4).val) (hx : (s 0).val < 2*(s 1).val) :
    ∃ t, Bound z trial s t 6 ∧ Saved s t ∧ t 1 = s 1 ∧ t 4 = s 4 ∧
      (t 0).val < (s 1).val ∧ t 2 + (((t 0).val/d:ℕ):Word w) = s 2 + (((s 0).val/d:ℕ):Word w) := by
  let a := gate s .lt 3 0 1
  let b := gate a .sub 0 0 1
  let c := gate b .add 2 2 4
  let g : Block := .op .add 0 0 1 ▷ .op .sub 2 2 4
  have hc : (c 3).val = if (s 0).val < (s 1).val then 1 else 0 := by
    change (alu .lt (s 0) (s 1)).val = _
    simp only [alu,wrap]
    split <;> exact Nat.mod_eq_of_lt (by have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hw.ne'; omega)
  by_cases h : (s 0).val < (s 1).val
  · rw [ite_eq_left h] at hc
    let e := gate c .add 0 0 1
    let t := gate e .sub 2 2 4
    have hg : Does z (.guard 3 g) c t 3 := .take (by omega) (.seq (.op ..) (.op ..))
    have hr : t 0 = s 0 := by
      change alu .add (alu .sub (s 0) (s 1)) (s 1) = _
      rw [addEq,subEq,sub_add_cancel]
    have hq : t 2 = s 2 := by
      change alu .sub (alu .add (s 2) (s 4)) (s 4) = _
      rw [addEq,subEq,add_sub_cancel_right]
    exact ⟨t,⟨6,le_rfl,.seq (.op ..) (.seq (.op ..) (.seq (.op ..) hg))⟩,
      ⟨rfl,rfl,rfl⟩,rfl,rfl,by rw [hr]; exact h,by rw [hr,hq]⟩
  · rw [ite_eq_right h] at hc
    have hg : Does z (.guard 3 g) c c 1 := .skip hc
    have hr : (c 0).val = (s 0).val - (s 1).val := by
      change (alu .sub (s 0) (s 1)).val = _
      rw [subEq,Fin.sub_val_of_le (show s 1 ≤ s 0 from le_of_not_gt h)]
    have he : (s 0).val / d = (s 4).val + (c 0).val / d := by
      conv => lhs; lhs; rw [show (s 0).val = (c 0).val+d*(s 4).val by omega]
      rw [Nat.add_mul_div_left _ _ hd,add_comm]
    refine ⟨c,⟨4,by decide,.seq (.op ..) (.seq (.op ..) (.seq (.op ..) hg))⟩,
      ⟨rfl,rfl,rfl⟩,rfl,rfl,by omega,?_⟩
    change alu .add (s 2) (s 4) + _ = _
    rw [addEq,he,Nat.cast_add,castVal,add_assoc]

theorem divPass (hw : 0 < w) (z : Word w) (s : Bank w) (hd : 0 < d)
    (hy : (s 1).val = d*(s 4).val) (hx : (s 0).val < 2*(s 1).val) :
    ∃ t, Bound z divBody s t 9 ∧ Saved s t ∧ (t 1).val = (s 1).val/2 ∧
      (t 4).val = (s 4).val/2 ∧ (t 0).val < (s 1).val ∧
      t 2 + (((t 0).val/d:ℕ):Word w) = s 2 + (((s 0).val/d:ℕ):Word w) := by
  obtain ⟨u,hu,hk,h1,h4,hr,hq⟩ := trialSpec hw z s hd hy hx
  let a := set u 3 (wrap w 1)
  let b := gate a .shr 1 1 3
  let t := gate b .shr 4 4 3
  refine ⟨t,hu.seq (Does.seq (.one u 3) (.seq (.op a .shr 1 1 3) (.op b .shr 4 4 3))).bound,
    hk,?_,?_,hr,hq⟩
  · change (alu .shr (u 1) (wrap w 1)).val = _
    rw [wrapEq,Nat.cast_one,h1,half hw]
  · change (alu .shr (u 4) (wrap w 1)).val = _
    rw [wrapEq,Nat.cast_one,h4,half hw]

