import FastCyclicWord
import PaperBits
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Width
open Line Line.Fixed Line.ZTransform
open Tensor (Cap capOne capTwo capFour)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N n i j a b k t d w B e f r m : ℕ} {u v : Code}

open Rectangles.Paper (Word wrap alu State Program put Runs)
-- The comparison stage receives the positive and negative parts of the
-- low-precision value in r0,r1 and the negative part of the refined value
-- in r2. Only the tie path inspects r2. The result is returned in r5.
def compareProgram : Program :=
  [.one 3, .alu .add 4 3 3, .alu .lt 5 3 0, .branch 5 5, .halt,
   .alu .lt 6 3 1, .branch 6 8, .halt, .alu .lt 5 2 4, .halt]

def loadArgs (w : ℕ) (x y : ℤ) (mem : ℕ → Word w) : State w :=
  ⟨0,fun r => match r.val with
    | 0 => (parts w x).1
    | 1 => (parts w x).2
    | 2 => (parts w y).2
    | _ => wrap w 0,mem⟩

theorem ltVal (hw : 2 ≤ w) (a b : Word w) :
    (alu .lt a b).val = if a.val < b.val then 1 else 0 := by
  have hp : 2 < 2^w := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hw)
  simp only [alu,wrap]
  split <;> exact Nat.mod_eq_of_lt (by omega)

theorem compareRuns (hw : 2 ≤ w) (x y : ℤ) (mem : ℕ → Word w) (m : ℕ) :
    ∃ (s : State w) (k b : ℕ), Runs compareProgram m (loadArgs w x y mem) s k b ∧
      k ≤ 8 ∧ s.mem = mem ∧ (s.reg 5).val = (testWord w x y).toNat := by
  let s0 := loadArgs w x y mem
  let s1 := put s0 3 (wrap w 1)
  let s2 := put s1 4 (alu .add (s1.reg 3) (s1.reg 3))
  let s3 := put s2 5 (alu .lt (s2.reg 3) (s2.reg 0))
  have h5 : (s3.reg 5).val = (alu .lt (wrap w 1) (parts w x).1).val := rfl
  have hp : 2 < 2^w := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hw)
  have he : alu .add (wrap w 1) (wrap w 1) = wrap w 2 := by
    change wrap w ((wrap w 1).val + (wrap w 1).val) = _
    rw [show (wrap w 1).val = 1 from Nat.mod_eq_of_lt (by omega)]
  let s4 := {s3 with pc := if (s3.reg 5).val = 0 then 5 else 4}
  have firstRun (s : State w) (k : ℕ) (h : ∃ b, Runs compareProgram m s4 s k b) :
      ∃ b, Runs compareProgram m s0 s (k+4) b := by
    obtain ⟨b,hb⟩ := h
    exact ⟨_,.more (t:=s1) rfl (.more (t:=s2) rfl (.more (t:=s3) rfl (.more (t:=s4) rfl hb)))⟩
  have h5' := ltVal hw (wrap w 1) (parts w x).1
  by_cases ha : (s3.reg 5).val = 0
  · have h4 : s4 = {s3 with pc := 5} := by simp only [s4,ite_eq_left ha]
    let s6 := put {s3 with pc := 5} 6 (alu .lt (s3.reg 3) (s3.reg 1))
    let s7 := {s6 with pc := if (s6.reg 6).val = 0 then 8 else 7}
    have secondRun (s : State w) (k : ℕ) (h : ∃ b, Runs compareProgram m s7 s k b) :
        ∃ b, Runs compareProgram m s4 s (k+2) b := by
      rw [h4]
      obtain ⟨b,hb⟩ := h
      exact ⟨_,.more (t:=s6) rfl (.more (t:=s7) rfl hb)⟩
    have h6 : (s6.reg 6).val = (alu .lt (wrap w 1) (parts w x).2).val := rfl
    have h6' := ltVal hw (wrap w 1) (parts w x).2
    by_cases hb : (s6.reg 6).val = 0
    · let last := put {s6 with pc := 8} 5 (alu .lt (s6.reg 2) (s6.reg 4))
      have h7 : s7 = {s6 with pc := 8} := by simp only [s7,ite_eq_left hb]
      obtain ⟨b,h⟩ := firstRun last _ (secondRun last 2 (by
        rw [h7]; exact ⟨_,.more (t:=last) rfl (.halt rfl)⟩))
      refine ⟨last,8,b,h,by decide,rfl,?_⟩
      change (alu .lt (parts w y).2 (alu .add (wrap w 1) (wrap w 1))).val = _
      rw [he,testWord,← h5,ha,← h6,hb,ltVal hw]
      split <;> decide
    · have h7 : s7 = {s6 with pc := 7} := by simp only [s7,ite_eq_right hb]
      obtain ⟨b,h⟩ := firstRun _ _ (secondRun {s6 with pc := 7} 1 (by
        rw [h7]; exact ⟨_,.halt rfl⟩))
      refine ⟨_,7,b,h,by decide,rfl,?_⟩
      change (s3.reg 5).val = _
      have hv : (s6.reg 6).val = 1 := by rw [h6,h6'] at hb ⊢; split <;> split at hb <;> omega
      rw [testWord,← h5,ha,← h6,hv]
      rfl
  · have h4 : s4 = {s3 with pc := 4} := by simp only [s4,ite_eq_right ha]
    obtain ⟨b,h⟩ := firstRun {s3 with pc := 4} 1 (by rw [h4]; exact ⟨_,.halt rfl⟩)
    refine ⟨_,5,b,h,by decide,rfl,?_⟩
    change (s3.reg 5).val = _
    have hv : (s3.reg 5).val = 1 := by rw [h5,h5'] at ha ⊢; split <;> split at ha <;> omega
    rw [testWord,← h5,hv]
    rfl

theorem signRuns (h : Sign (limit n N) n u)
    (mem : ℕ → Word (widthAt n N)) (m : ℕ) :
    let w := widthAt n N
    let x := (u.eval 3).1
    let y := (u.eval (depth n u+2)).1
    ∃ (s : State w) (k b : ℕ), Runs compareProgram m (loadArgs w x y mem) s k b ∧
      k ≤ 8 ∧ b ≤ 48*w ∧ s.mem = mem ∧ (s.reg 5).val = (nonneg n u).toNat := by
  have hw := capacity n N
  obtain ⟨s,k,b,hr,hk,hm,hv⟩ := compareRuns (by omega : 2 ≤ widthAt n N)
    (u.eval 3).1 (u.eval (depth n u+2)).1 mem m
  rw [signWord h] at hv
  have hb := (Rectangles.Paper.runBound (by omega) hr).trans (Nat.mul_le_mul_left _ hk)
  exact ⟨s,k,b,hr,hk,hb.trans_eq (by ring),hm,hv⟩

