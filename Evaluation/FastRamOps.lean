import Mathlib.Data.ZMod.Defs
import FastRamBlock
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

theorem subEq (x y : Word w) : alu .sub x y = x-y := by
  apply Fin.ext
  rw [Fin.val_sub]
  change (2^w+x.val-y.val) % 2^w = _
  rw [show 2^w+x.val-y.val = 2^w-y.val+x.val by have := y.isLt; omega]

theorem addEq (x y : Word w) : alu .add x y = x+y := rfl
theorem wrapEq (i : ℕ) : wrap w i = (i:Word w) := rfl
theorem valNat (h : i < 2^w) : (i:Word w).val = i := by
  rw [Fin.val_natCast,Nat.mod_eq_of_lt h]
theorem castVal (x : Word w) : (x.val:Word w) = x := by
  apply Fin.ext
  exact valNat x.isLt

theorem oneVal (hw : 0 < w) : (1:Word w).val = 1 := by
  simpa only [Nat.cast_one] using valNat (show 1 < 2^w from one_lt_pow₀ (by decide) hw.ne')

theorem low (hw : 0 < w) (x : Word w) : (alu .band x 1).val = x.val%2 := by
  have hn := x.isLt
  simp only [alu,wrap,oneVal hw,Nat.and_one_is_mod]
  exact Nat.mod_eq_of_lt ((Nat.mod_le _ _).trans_lt hn)

theorem shift (x y : Word w) : (alu .shr x y).val = x.val / 2^y.val := by
  simp only [alu,wrap,Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt x.isLt)

theorem half (hw : 0 < w) (x : Word w) : (alu .shr x 1).val = x.val / 2 := by
  rw [shift,oneVal hw,pow_one]

theorem power (hw : b < w) : alu .shl (1:Word w) (b:Word w) = 2^b := by
  have hb : b < 2^w := hw.trans Nat.lt_two_pow_self
  simp only [alu,oneVal (by omega : 0 < w),valNat hb,ite_eq_left hw,Nat.shiftLeft_eq,
    one_mul,wrapEq,Nat.cast_pow,Nat.cast_ofNat]

-- The invariant holds modulo 2^w even for negative signed operands.
theorem limb (hw : 0 < w) (x y z : Word w) :
    (if (alu .band y 1).val = 0 then z else z+x) +
      (x+x) * alu .shr y 1 = z + x*y := by
  have he : y = ((y.val%2:ℕ):Word w) + 2*alu .shr y 1 := by
    conv => rhs; arg 2; arg 2; rw [← castVal (alu .shr y 1),half hw]
    rw [← Nat.cast_ofNat (R:=Word w) (n:=2),← Nat.cast_mul,← Nat.cast_add,
      Nat.mod_add_div,castVal]
  rw [low hw]
  conv => rhs; arg 2; arg 2; rw [he]
  have h : y.val%2 = 0 ∨ y.val%2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> norm_num <;> ring

def Bound (z : Word w) (u : Block) (s t : Bank w) (k : ℕ) :=
  ∃ i ≤ k, Does z u s t i

variable {z : Word w} {u v : Block} {s t r : Bank w}
theorem Bound.seq (h : Bound z u s t i) (g : Bound z v t r j) :
    Bound z (u ▷ v) s r (i+j) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := g
  exact ⟨_,Nat.add_le_add ha hb,.seq ea eb⟩

theorem Does.bound (h : Does z u s t i) : Bound z u s t i := ⟨_,le_rfl,h⟩

theorem Bound.up (h : Bound z u s t i) (hij : i ≤ j) : Bound z u s t j := by
  obtain ⟨a,ha,ea⟩ := h
  exact ⟨_,ha.trans hij,ea⟩

