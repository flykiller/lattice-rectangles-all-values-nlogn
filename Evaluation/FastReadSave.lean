import FastReadDirectory

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

namespace Directory
variable {D : ℕ}

def save (r : Reg) (i : ℕ) : Code := .cpu (addressAt i) ⋆ₘ .write 4 r

theorem saveSpec (s : Bank w) (M : Mem w) (r : Reg) (hi : i < m) (hm : m ≤ 2^w) :
    Run m (save r i) s M (scratch s i) (Function.update M i (scratch s i r)) (i+3) := by
  have he : (scratch s i 4).val = i := valNat (hi.trans_le hm)
  have t := Run.write (m:=m) (scratch s i) M 4 r (he.trans_lt hi)
  rw [he] at t
  exact Run.seq (i:=i+2) (j:=1) (.cpu (addressAtSpec s (M 0) i)) t

def saveRequest : Code :=
  .cpu (.op .bor 5 3 3) ⋆ₘ save 0 9 ⋆ₘ save 1 10 ⋆ₘ save 2 11 ⋆ₘ save 5 12

def arguments (s : Bank w) (M : Mem w) :=
  Function.update (Function.update (Function.update
    (Function.update M 9 (s 0)) 10 (s 1)) 11 (s 2)) 12 (s 3)

theorem saveRequestLen : saveRequest.len = 55 := by decide

theorem saveRequestSpec (s : Bank w) (M : Mem w) (hi : 13 ≤ m) (hm : m ≤ 2^w) :
    ∃ t, Run m saveRequest s M t (arguments s M) 55 ∧ t 0 = s 0 := by
  let r := gate s .bor 5 3 3
  have h : Run m (.cpu (.op .bor 5 3 3)) s M r M 1 := .cpu (.op ..)
  have h₁ := saveSpec r M 0 (by omega : 9 < m) hm
  let M₁ := Function.update M 9 (s 0)
  have h₂ := saveSpec (scratch r 9) M₁ 1 (by omega : 10 < m) hm
  let M₂ := Function.update M₁ 10 (s 1)
  have h₃ := saveSpec (scratch (scratch r 9) 10) M₂ 2 (by omega : 11 < m) hm
  let M₃ := Function.update M₂ 11 (s 2)
  let t := scratch (scratch (scratch r 9) 10) 11
  have h₄ := saveSpec t M₃ 5 (by omega : 12 < m) hm
  have he : scratch t 12 5 = s 3 := copyEq (s 3)
  rw [he] at h₄
  exact ⟨_,h.seq (h₁.seq (h₂.seq (h₃.seq h₄))),rfl⟩

theorem argumentsKeep (s : Bank w) (M : Mem w) (hi : 13 ≤ i) :
    arguments s M i = M i := by
  rw [arguments,Function.update_of_ne (by omega : i ≠ 12),Function.update_of_ne (by omega : i ≠ 11),
    Function.update_of_ne (by omega : i ≠ 10),Function.update_of_ne (by omega : i ≠ 9)]

end Directory
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
