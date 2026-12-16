import FastCellSetup
import FastRamSquare

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Scan

/-- Registers 0 and 1 are a cursor and an exclusive end address. The
    maximum accumulates in register 2. Registers 5 through 7 stay live. -/
def takeMax : Code :=
  .cpu (.op .lt 4 2 3) ⋆ₘ .guard 4 (.cpu (.op .bor 2 3 3))

def advance : Block := .one 3 ▷ .op .add 0 0 3 ▷ .op .lt 4 0 1

def body : Code := .read 3 0 ⋆ₘ takeMax ⋆ₘ .cpu advance

def code : Code :=
  .cpu (.op .sub 2 2 2 ▷ .op .lt 4 0 1) ⋆ₘ .loop 4 body

theorem length : code.len = 12 := by decide

theorem ltVal (hw : 0 < w) (x y : Word w) :
    (alu .lt x y).val = if x.val < y.val then 1 else 0 := by
  simp only [alu,wrap]
  split
  · exact Nat.mod_eq_of_lt (by exact one_lt_pow₀ (by decide) hw.ne')
  · exact Nat.zero_mod _

theorem take (hw : 0 < w) (m : ℕ) (s : Bank w) (M : Mem w) :
    ∃ t k, Run m takeMax s M t M k ∧ k ≤ 3 ∧
      (t 2).val = max (s 2).val (s 3).val ∧ t 0 = s 0 ∧ t 1 = s 1 ∧
      t 5 = s 5 ∧ t 6 = s 6 ∧ t 7 = s 7 := by
  let r := gate s .lt 4 2 3
  have ht : Run m (.cpu (.op .lt 4 2 3)) s M r M 1 := .cpu (.op ..)
  have he : (r 4).val = if (s 2).val < (s 3).val then 1 else 0 := ltVal hw _ _
  split at he
  · next h =>
    let t := gate r .bor 2 3 3
    have hc : Run m (.cpu (.op .bor 2 3 3)) r M t M 1 := .cpu (.op ..)
    refine ⟨_,_,ht.seq (.take (by omega : (r 4).val ≠ 0) hc),le_rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
    change (alu .bor (s 3) (s 3)).val = _
    rw [copyEq,max_eq_right h.le]
  · next h =>
    exact ⟨_,_,ht.seq (.skip he),by decide,(max_eq_left (le_of_not_gt h)).symm,
      rfl,rfl,rfl,rfl,rfl⟩

def Active (s : Bank w) := (s 4).val = if (s 0).val < (s 1).val then 1 else 0

def Keep (s t : Bank w) : Prop := t 5 = s 5 ∧ t 6 = s 6 ∧ t 7 = s 7

theorem Keep.trans {r t : Bank w} (h : Keep s t) (j : Keep t r) : Keep s r :=
  ⟨j.1.trans h.1,j.2.1.trans h.2.1,j.2.2.trans h.2.2⟩

theorem step (hw : 0 < w) (hm : (s 1).val ≤ m) (h : (s 0).val < (s 1).val) (M : Mem w) :
    ∃ t k, Run m body s M t M k ∧ k ≤ 7 ∧ Active t ∧
      (t 0).val = (s 0).val+1 ∧ t 1 = s 1 ∧
      (t 2).val = max (s 2).val (M (s 0).val).val ∧ Keep s t := by
  let u := set s 3 (M (s 0).val)
  have hr := Run.read s M 3 0 (h.trans_le hm)
  obtain ⟨r,k,hk,hb,he,h0,h1,h5,h6,h7⟩ := take hw m u M
  let z := gate (set r 3 (wrap w 1)) .add 0 0 3
  let t := gate z .lt 4 0 1
  have ha : Run m (.cpu advance) r M t M 3 := .cpu (.seq (.one ..) (.seq (.op ..) (.op ..)))
  refine ⟨_,_,hr.seq (hk.seq ha),by omega,ltVal hw _ _,?_,h1,he,h5,h6,h7⟩
  change (alu .add (r 0) (wrap w 1)).val = _
  rw [h0,show u 0 = s 0 from rfl,addEq,wrapEq,← castVal (s 0),← Nat.cast_add]
  have hl := (s 1).isLt
  rw [valNat (by omega : (s 0).val + 1 < 2^w),castVal]

end Cells.Scan

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
