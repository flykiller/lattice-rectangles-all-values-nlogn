import FastRamFillTable

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b off a N i k : ℕ} {s : Bank w} {M : Mem w}

/-- Cells N and N+1 hold the two parameters of the table, which follows them. -/
structure Saved (m N b : ℕ) (M : Mem w) : Prop where
  table : DigitTable m b (N+2) M
  shift : (M N).val = b
  mask : (M (N+1)).val = radix b - 1

structure Registers (N b : ℕ) (s : Bank w) : Prop where
  shift : (s 6).val = b
  mask : (s 5).val = radix b - 1
  base : (s 7).val = N+2

def locateHeader : Block := .one 4 ▷ .op .sub 1 7 4 ▷ .op .sub 0 1 4
def locations (s : Bank w) :=
  gate (gate (set s 4 (wrap w 1)) .sub 1 7 4) .sub 0 1 4

def publish : Code := .cpu locateHeader ⋆ₘ .write 0 6 ⋆ₘ .write 1 5
def withHeader (M : Mem w) (s : Bank w) (N : ℕ) : Mem w :=
  Function.update (Function.update M N (s 6)) (N+1) (s 5)

theorem locateHeaderSpec (hs : Registers N b s) (z : Word w) :
    Does z locateHeader s (locations s) 3 ∧ (locations s 0).val = N ∧
      (locations s 1).val = N+1 := by
  have he : N+2 < 2^w := hs.base.symm.trans_lt (s 7).isLt
  have hd : s 7 = ((N+2:ℕ):Word w) := by rw [← hs.base,castVal]
  have hx : alu .sub (s 7) (wrap w 1) = ((N+1:ℕ):Word w) := by
    rw [subEq,hd,wrapEq,← Nat.cast_sub (by omega : 1 ≤ N+2)]
    rfl
  refine ⟨.seq (.one ..) (.seq (.op ..) (.op ..)),?_,?_⟩
  · change (alu .sub (alu .sub (s 7) (wrap w 1)) (wrap w 1)).val = _
    rw [hx,subEq,wrapEq,← Nat.cast_sub (by omega : 1 ≤ N+1),Nat.add_sub_cancel]
    exact valNat (by omega)
  · change (alu .sub (s 7) (wrap w 1)).val = _
    rw [hx,valNat (by omega : N+1 < 2^w)]

theorem withHeaderSpec (hs : Registers N b s) (ht : DigitTable m b (N+2) M) :
    Saved m N b (withHeader M s N) ∧
    ∀ a, a < N ∨ N+2 ≤ a → withHeader M s N a = M a := by
  have h (a : ℕ) (ha : a < N ∨ N+2 ≤ a) : withHeader M s N a = M a := by
    rw [withHeader,Function.update_of_ne (by omega : a ≠ N+1),
      Function.update_of_ne (by omega : a ≠ N)]
  refine ⟨⟨⟨ht.fits,ht.room,?_⟩,?_,?_⟩,h⟩
  · intro i hi j hj
    rw [h _ (Or.inr (Nat.le_add_right ..)),ht.read i hi j hj]
  · rw [withHeader,Function.update_of_ne (by omega : N ≠ N+1),Function.update_self,hs.shift]
  · rw [withHeader,Function.update_self,hs.mask]

theorem publishSpec (hs : Registers N b s) (ht : DigitTable m b (N+2) M) :
    Run m publish s M (locations s) (withHeader M s N) 5 ∧
      (locations s 0).val = N ∧ Registers N b (locations s) ∧
      Saved m N b (withHeader M s N) ∧
      ∀ a, a < N ∨ N+2 ≤ a → withHeader M s N a = M a := by
  obtain ⟨hc,h0,h1⟩ := locateHeaderSpec hs (M 0)
  have := ht.room
  refine ⟨?_,h0,⟨hs.shift,hs.mask,hs.base⟩,withHeaderSpec hs ht⟩
  have hh := Run.write (m:=m) (locations s) M 0 6 (by omega)
  rw [h0] at hh
  have he := Run.write (m:=m) (locations s)
    (Function.update M N (locations s 6)) 1 5 (by omega)
  rw [h1] at he
  exact .seq (.cpu hc) (.seq hh he)

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
