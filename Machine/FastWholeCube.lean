import FastWholeShort

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Whole
open Service.Choose
variable {r t : Bank w} {b D E : ℕ} {u : Fragment} {v : Code}

theorem cubicRoom {f : ℕ → ℕ} (h : Cubic f) (B : ℕ) :
    ∃ a ≥ B, 0 < a ∧ f a < 2^a := by
  obtain ⟨D,hd⟩ := h
  let b := D+B+4
  have hb : 4 ≤ b := by unfold b;omega
  have hh : D ≤ 2^b := (show D ≤ b by unfold b;omega).trans Nat.lt_two_pow_self.le
  have hk : 8*b+1 ≤ 2^(3+b) := by
    rw [pow_add]
    have := Nat.lt_two_pow_self (n:=b)
    omega
  refine ⟨8*b,by unfold b;omega,by omega,?_⟩
  calc
    _ ≤ _ := hd _
    _ ≤ 2^b*(2^(3+b))^3 := Nat.mul_le_mul hh (Nat.pow_le_pow_left hk _)
    _ = 2^(b+(3+b)*3) := by rw [← pow_mul,← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

def code (u : Fragment) (c L a : ℕ) :=
  Service.Choose.pick L (Short.code L) (Reap.machine u a c)

theorem length (u : Fragment) (c L a : ℕ) :
    (code u c L a).len = L+10+(Short.code L).len+boot.len+(u.code a c).len := by
  rw [code,pickLen,Reap.machine,Code.len,← add_assoc]

theorem cubic (u : Fragment) (c L : ℕ) : Cubic (fun a ↦ (code u c L a).len) := by
  obtain ⟨D,hd⟩ := (Cubic.const (L+10+(Short.code L).len+boot.len)).add (u.cubic c)
  let d := (code u c L 0).len
  refine ⟨D+d,fun a ↦ ?_⟩
  rw [Nat.add_mul]
  cases a with
  | zero =>
    exact le_trans (Nat.le_mul_of_pos_right d (by decide : 0 < (0+1)^3)) (Nat.le_add_left _ _)
  | succ a =>
    dsimp only
    rw [length]
    exact ((Nat.add_le_add_left (u.length _ c (Nat.succ_pos a)) _).trans (hd _)).trans
      (Nat.le_add_right _ _)

structure Room (u : Fragment) (c L B a : ℕ) : Prop where
  width : B ≤ a
  positive : 0 < a
  whole : ∀ N, (code u c L a).len < 2^(a*precision N)

theorem choose (u : Fragment) (c L B : ℕ) : ∃ a, Room u c L B a := by
  obtain ⟨a,ha,hp,hc⟩ := cubicRoom (cubic u c L) B
  exact ⟨a,ha,hp,fun N ↦ hc.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ (precisionPos N)))⟩
end Whole
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
