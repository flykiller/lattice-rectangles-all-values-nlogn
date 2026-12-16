import FastIndexSelected

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w u v e : ℕ} 

open Line Line.Fixed Level Transfer

def minusOneWord (x : Word w) : Word w := alu .sub x (alu .lt 0 x)

theorem minusOneEq (he : e < 2^w) :
    minusOneWord (e:Word w) = ((e-1:ℕ) : Word w) := by
  unfold minusOneWord
  rw [subEq]
  change (e:Word w) - wrap w (if 0 < (e:Word w).val then 1 else 0) = _
  rw [valNat he,wrapEq]
  by_cases hp : 0 < e
  · rw [ite_eq_left hp,← Nat.cast_sub hp]
  · simp [show e = 0 by omega]

theorem shrinkEq (he : e < 2^w) (hu : u < w) :
    alu .shr (e:Word w) (u:Word w) = ((e/2^u:ℕ) : Word w) := by
  rw [← castVal (alu .shr ..),shift,valNat he,valNat (hu.trans Nat.lt_two_pow_self)]

theorem growEq (e : ℕ) (hu : u < w) :
    alu .shl (e:Word w) (u:Word w) = ((e*2^u:ℕ) : Word w) := by
  have ht := valNat (hu.trans Nat.lt_two_pow_self)
  rw [shiftLeft _ _ (by rw [ht]; exact hu),ht,← Nat.cast_mul]
  rfl

def skipDiff (d D e : ℕ) := floorBlock d e - floorBlock d e / D * D

theorem floorLe (d e : ℕ) : floorBlock d e ≤ e :=
  (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)

theorem skipDiffEq (he : e < 2^w) (d D : ℕ) :
    ((skipDiff d D e : Word w)).val = 0 ↔ ¬ enabled d D e := by
  have ht := Nat.div_mul_le_self (floorBlock d e) D
  have hb : skipDiff d D e < 2^w :=
    (Nat.sub_le ..).trans_lt ((floorLe d e).trans_lt he)
  rw [valNat hb]
  unfold skipDiff enabled
  omega

def rowCommand (x u : Word w) := alu .shr (minusOneWord x) u
def floorCommand (x u : Word w) := alu .shl (rowCommand x u) u
def diffCommand (x u v : Word w) :=
  let r := floorCommand x u
  alu .sub r (alu .shl (alu .shr r v) v)

theorem rowCommandEq (he : e < 2^w) (hu : u < w) :
    rowCommand (e:Word w) (u:Word w) = (blockRow (2^u) e : Word w) := by
  rw [rowCommand,minusOneEq he,shrinkEq ((Nat.sub_le ..).trans_lt he) hu]
  rfl

theorem floorCommandEq (he : e < 2^w) (hu : u < w) :
    floorCommand (e:Word w) (u:Word w) = (floorBlock (2^u) e : Word w) := by
  rw [floorCommand,rowCommandEq he hu,growEq _ hu]
  rfl

theorem diffCommandEq (he : e < 2^w) (hu : u < w) (hv : v < w) :
    diffCommand (e:Word w) (u:Word w) (v:Word w) =
      (skipDiff (2^u) (2^v) e : Word w) := by
  have ht := (floorLe (2^u) e).trans_lt he
  simp only [diffCommand,floorCommandEq he hu,shrinkEq ht hv,growEq _ hv,subEq]
  rw [← Nat.cast_sub (Nat.div_mul_le_self _ _)]
  rfl

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
