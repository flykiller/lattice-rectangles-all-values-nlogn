import FastRamLookup

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b off i j k : ℕ} {M L : Mem w} {s : Bank w}

-- Cells outside the initialized prefix retain their original contents.
structure Filled (b off k : ℕ) (M L : Mem w) : Prop where
  inside : ∀ u < radix b, ∀ v < radix b, u*radix b+v < k →
    L (off + (u*radix b+v)) = ((u*v:ℕ) : Word w)
  outside : ∀ a, a < off ∨ off+k ≤ a → L a = M a

theorem Filled.start (b off : ℕ) (M : Mem w) : Filled b off 0 M M :=
  ⟨fun _ _ _ _ h ↦ False.elim (Nat.not_lt_zero _ h), fun _ _ ↦ rfl⟩

theorem keyUnique {B u v i j : ℕ} (hj : j < B) (hv : v < B)
    (he : u*B+v = i*B+j) : u = i ∧ v = j := by
  have h : u = i := by
    rcases lt_trichotomy u i with hl|hl|hl
    · have h₁ := Nat.mul_le_mul_right B hl
      rw [Nat.succ_mul] at h₁
      omega
    · exact hl
    · have h₁ := Nat.mul_le_mul_right B hl
      rw [Nat.succ_mul] at h₁
      omega
  subst u
  exact ⟨rfl,Nat.add_left_cancel he⟩

theorem Filled.push (h : Filled b off (i*radix b+j) M L) (hj : j < radix b) :
    Filled b off (i*radix b+(j+1)) M
      (Function.update L (off+(i*radix b+j)) ((i*j:ℕ) : Word w)) := by
  constructor
  · intro u hu v hv hk
    by_cases he : u*radix b+v = i*radix b+j
    · obtain ⟨rfl,rfl⟩ := keyUnique hj hv he
      exact Function.update_self ..
    · rw [Function.update_of_ne (by omega : off+(u*radix b+v) ≠ off+(i*radix b+j))]
      exact h.inside u hu v hv (by omega)
  · intro a ha
    rw [Function.update_of_ne (by omega : a ≠ off+(i*radix b+j))]
    exact h.outside a (by omega)

theorem indexLt {B : ℕ} (hi : i < B) (hj : j < B) : i*B+j < B*B := by
  have h := Nat.mul_le_mul_right B hi
  rw [Nat.succ_mul] at h
  exact (Nat.add_lt_add_left hj _).trans_le h

structure Layout (w m b off : ℕ) : Prop where
  shift : b < w
  fits : m ≤ 2^w
  room : off + radix b * radix b ≤ m

theorem Layout.small (h : Layout w m b off) : radix b < 2^w :=
  pow_lt_pow_right₀ (by decide) h.shift

theorem Layout.addr (h : Layout w m b off) (hi : i < radix b) (hj : j < radix b) :
    off+(i*radix b+j) < m :=
  (Nat.add_lt_add_left (indexLt hi hj) _).trans_le h.room

theorem Filled.table (h : Filled b off (radix b*radix b) M L) (hl : Layout w m b off) :
    DigitTable m b off L :=
  ⟨hl.fits,hl.room,fun i hi j hj ↦ h.inside i hi j hj (indexLt hi hj)⟩

structure Header (b off i : ℕ) (s : Bank w) : Prop where
  remaining : s 0 = ((radix b-i:ℕ) : Word w)
  row : s 4 = (i:Word w)
  shift : (s 6).val = b
  base : (s 7).val = off

structure RowStart (b off i : ℕ) (s : Bank w) : Prop extends Header b off i s where
  cursor : s 5 = ((off+i*radix b:ℕ) : Word w)

structure CellState (b off i j : ℕ) (s : Bank w) : Prop extends Header b off i s where
  cursor : s 5 = ((off+(i*radix b+j):ℕ) : Word w)
  left : s 1 = ((radix b-j:ℕ) : Word w)
  acc : s 2 = ((i*j:ℕ) : Word w)

def updateCell : Block :=
  .op .add 2 2 4 ▷ .one 3 ▷ .op .add 5 5 3 ▷ .op .sub 1 1 3

def advanceCell (s : Bank w) :=
  gate (gate (set (gate s .add 2 2 4) 3 (wrap w 1)) .add 5 5 3) .sub 1 1 3

theorem updateCellSpec (s : Bank w) (z : Word w) : Does z updateCell s (advanceCell s) 4 :=
  .seq (.op ..) (.seq (.one ..) (.seq (.op ..) (.op ..)))

theorem CellState.advance (hs : CellState b off i j s) (hj : j < radix b) :
    CellState b off i (j+1) (gate (advanceCell s) .sub 3 3 3) := by
  refine ⟨⟨hs.remaining,hs.row,hs.shift,hs.base⟩,?_,?_,?_⟩
  · change alu .add (s 5) (wrap w 1) = _
    rw [hs.cursor,addEq,wrapEq,← Nat.cast_add]
    congr 1
  · change alu .sub (s 1) (wrap w 1) = _
    rw [hs.left,subEq,wrapEq,← Nat.cast_sub (show 1 ≤ radix b-j by omega)]
    congr 1
  · change alu .add (s 2) (s 4) = _
    rw [addEq,hs.acc,hs.row,Nat.mul_succ,Nat.cast_add]

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
