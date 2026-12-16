import FastRamSign

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m b R : ℕ} {s : Bank w} {M : Mem w} {x : ℤ}

def complement (i : Reg) : Block :=
  .one 4 ▷ .op .sub 3 3 3 ▷ .op .sub 3 3 4 ▷ .op .sub i 3 i

def minusUnit (s : Bank w) := gate (gate (set s 4 (wrap w 1)) .sub 3 3 3) .sub 3 3 4
def complemented (s : Bank w) (i : Reg) := gate (minusUnit s) .sub i 3 i

theorem complementSpec (i : Reg) (h3 : i ≠ 3) (h4 : i ≠ 4) (s : Bank w) (z : Word w) :
    Does z (complement i) s (complemented s i) 4 ∧
      complemented s i i = -1-s i := by
  refine ⟨.seq (.one ..) (.seq (.op ..) (.seq (.op ..) (.op ..))),?_⟩
  have he : minusUnit s 3 = -1 := by
    change alu .sub (alu .sub (s 3) (s 3)) (wrap w 1) = _
    rw [subEq,subEq,sub_self,wrapEq,Nat.cast_one,zero_sub]
  have hi : minusUnit s i = s i := by
    simp only [minusUnit,gate,set,Function.update_of_ne h3,Function.update_of_ne h4]
  rw [complemented,gate,set,Function.update_self,subEq,he,hi]

def foldInput : Block :=
  .op .add 5 1 1 ▷ .op .lt 5 5 1 ▷ .guard 5 (complement 1)

def marked (s : Bank w) := gate (gate s .add 5 1 1) .lt 5 5 1

theorem foldInputSpec (hx : Width.Small R x) (hw : R+1 < w)
    (h1 : s 1 = (x:Word w)) (z : Word w) :
    ∃ t j, Does z foldInput s t j ∧ j ≤ 7 ∧ t 0 = s 0 ∧ t 1 = (payload x:Word w) ∧
      t 2 = s 2 ∧ ((t 5).val = 0 ↔ 0 ≤ x) := by
  have he : (marked s 5).val = 0 ↔ 0 ≤ x := by
    change (signWord (s 1)).val = 0 ↔ _
    rw [h1,signWordVal hx hw]
  have hc : ∀ t j, Does z (.guard 5 (complement 1)) (marked s) t j →
      Does z foldInput s t (1+(1+j)) := fun _ _ h ↦ .seq (.op ..) (.seq (.op ..) h)
  cases x with
  | ofNat a =>
    exact ⟨marked s,_,hc _ _ (.skip (he.mpr (Int.natCast_nonneg _))),by decide,rfl,h1,rfl,he⟩
  | negSucc a =>
    have hh : (marked s 5).val ≠ 0 := mt he.mp (by omega)
    obtain ⟨h,hv⟩ := complementSpec 1 (by decide) (by decide) (marked s) z
    refine ⟨_,_,hc _ _ (.take hh h),by decide,rfl,?_,rfl,he⟩
    rw [hv,show marked s 1 = (Int.negSucc a:Word w) from h1]
    exact (minusOne a).1

def saveSign : Code := .cpu foldInput ⋆ₘ .cpu (addressAt 8) ⋆ₘ .write 4 5

theorem saveSignSpec (ht : ArithmeticTables m N b M) (hn : 9 ≤ N)
    (hx : Width.Small R x) (hw : R+1 < w) (h1 : s 1 = (x:Word w)) :
    ∃ t T j, Run m saveSign s M t T j ∧ j ≤ 18 ∧ ArithmeticTables m N b T ∧
      t 0 = s 0 ∧ t 1 = (payload x:Word w) ∧ t 2 = s 2 ∧ ((T 8).val = 0 ↔ 0 ≤ x) ∧
      ∀ i ≥ 9, T i = M i := by
  have hm := ht.products.table.room
  obtain ⟨r,j,hc,hj,h0,hu,h2,hf⟩ := foldInputSpec hx hw h1 (M 0)
  have he : (scratch r 8 4).val = 8 :=
    valNat ((by omega : 8 < m).trans_le ht.room.fits)
  have hh := Run.write (m:=m) (scratch r 8) M 4 5 (he.trans_lt (by omega))
  rw [he] at hh
  refine ⟨_,_,_,(.cpu hc : Run m (.cpu foldInput) s M r M j).seq
    (.seq (.cpu (addressAtSpec r (M 0) 8)) hh),by omega,ht.below (by omega : 8 < N) _,
    h0,hu,h2,?_,fun i hi ↦ Function.update_of_ne (by omega : i ≠ 8) _ _⟩
  rw [Function.update_self]
  exact hf


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
