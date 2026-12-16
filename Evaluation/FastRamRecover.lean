import FastRamFoldInput

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m b a c : ℕ} {s : Bank w} {M : Mem w} {x y : ℤ}

def recover : Code :=
  loadAt 2 2 ⋆ₘ loadAt 1 8 ⋆ₘ .cpu (.guard 1 (complement 2))

def loadedSign (s : Bank w) (M : Mem w) :=
  set (scratch (set (scratch s 2) 2 (M 2)) 8) 1 (M 8)

theorem restoreQuotient (hy : 0 < y)
    (hq : s 2 = ((payload x / y.toNat : ℕ):Word w))
    (hf : (s 1).val = 0 ↔ 0 ≤ x) (z : Word w) :
    ∃ t j, Does z (.guard 1 (complement 2)) s t j ∧ j ≤ 5 ∧ t 2 = ((x/y:ℤ):Word w) ∧
      t 5 = s 5 ∧ t 6 = s 6 ∧ t 7 = s 7 := by
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, y = ((d+1:ℕ):ℤ) := ⟨y.toNat-1,by omega⟩
  cases x with
  | ofNat a =>
    exact ⟨s,1,.skip (hf.mpr (Int.natCast_nonneg _)),by decide,hq,rfl,rfl,rfl⟩
  | negSucc a =>
    have hh : (s 1).val ≠ 0 := mt hf.mp (by omega)
    obtain ⟨h,hv⟩ := complementSpec 2 (by decide) (by decide) s z
    refine ⟨_,_,.take hh h,by decide,?_,rfl,rfl,rfl⟩
    rw [hv,hq]
    exact (minusOne (a/(d+1))).2

theorem recoverSpec (ht : ArithmeticTables m N b M) (hs : Registers N b s) (hn : 9 ≤ N)
    (hy : 0 < y) (hq : M 2 = ((payload x / y.toNat : ℕ):Word w)) (hf : (M 8).val = 0 ↔ 0 ≤ x) :
    ∃ t j, Run m recover s M t M j ∧ j ≤ 21 ∧ Registers N b t ∧ t 2 = ((x/y:ℤ):Word w) := by
  have hm := ht.products.table.room
  let r := loadedSign s M
  have he : r 2 = ((payload x / y.toNat : ℕ):Word w) := hq
  obtain ⟨t,j,hj,hk,hu,h5,h6,h7⟩ := restoreQuotient hy he hf (M 0)
  have h1 := loadAtSpec s M 2 (by omega : 2 < m) ht.room.fits
  have h2 := loadAtSpec (set (scratch s 2) 2 (M 2)) M 1 (by omega : 8 < m) ht.room.fits
  refine ⟨t,_,h1.seq (h2.seq (.cpu hj)),by omega,⟨?_,?_,?_⟩,hu⟩
  · rw [h6]; exact hs.shift
  · rw [h5]; exact hs.mask
  · rw [h7]; exact hs.base

def floorCall (a c : ℕ) := saveSign ⋆ₘ divisionCall a c ⋆ₘ recover

theorem floorCallLen (a c : ℕ) :
    (floorCall a c).len = (divisionCode a (divisionRounds c)).len + 55 := by
  have h1 : saveSign.len = 18 := by decide
  have h2 : recover.len = 21 := by decide
  rw [floorCall,Code.len,Code.len,divisionCall,Code.len,divisionInputLen,h1,h2]
  omega


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
