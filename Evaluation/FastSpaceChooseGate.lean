import FastSpaceChooseTest

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k B C D K L R : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Service
open Line Line.Fixed RegularCount Tensor World World.Directory Setup Setup.SeriesWork
attribute [local irreducible] Directory.words Relocate.limit

namespace Choose
variable {u v : Code} {t : Bank w}

def switch : Code := .cpu (.op .sub 4 5 4)
def clear : Code := .cpu (.op .sub 4 4 4 ▷ .op .sub 5 5 5)
def mark : Code := .cpu (.one 5 ▷ .one 4)

theorem one (hw : 0 < w) : (wrap w 1).val ≠ 0 := by
  rw [wrapEq,Nat.cast_one,oneVal hw]
  decide

theorem flag (s : Bank w) (M : Mem w) :
    Run m mark s M (staged s (wrap w 1)) M 2 := .cpu (.seq (.one ..) (.one ..))

theorem no (s : Bank w) (M : Mem w) :
    Run m switch (staged s (wrap w 1)) M (staged s 0) M 1 := by
  have t : gate (staged s (wrap w 1)) .sub 4 5 4 = staged s 0 := by
    change set (staged s (wrap w 1)) 4 (alu .sub (wrap w 1) (wrap w 1)) = _
    rw [subEq,sub_self,staged,writeSelf]
    rfl
  rw [← t]
  exact .cpu (.op ..)

theorem yes (s : Bank w) (M : Mem w) :
    Run m switch (staged s 0) M (staged s (wrap w 1)) M 1 := by
  have t : gate (staged s 0) .sub 4 5 4 = staged s (wrap w 1) := by
    change set (staged s 0) 4 (alu .sub (wrap w 1) 0) = _
    rw [subEq,sub_zero,staged,writeSelf]
    rfl
  rw [← t]
  exact .cpu (.op ..)

theorem restore (M : Mem w) (h : s 4 = 0) (g : s 5 = 0) :
    Run m clear (staged s (wrap w 1)) M s M 2 := by
  have hh : Does (M 0) (.op .sub 4 4 4 ▷ .op .sub 5 5 5) (staged s (wrap w 1))
      (gate (gate (staged s (wrap w 1)) .sub 4 4 4) .sub 5 5 5) 2 :=
    .seq (.op ..) (.op ..)
  have he : gate (gate (staged s (wrap w 1)) .sub 4 4 4) .sub 5 5 5 = s := by
    simp only [gate,subEq,sub_self,staged,writeSelf]
    funext r
    by_cases hr : r = 5
    · rw [hr,g]
      exact Function.update_self ..
    by_cases hr' : r = 4
    · rw [hr',h]
      rfl
    simp only [set,Function.update_of_ne hr,Function.update_of_ne hr']
  rw [he] at hh
  exact .cpu hh

end Choose
end Cells.Service

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
