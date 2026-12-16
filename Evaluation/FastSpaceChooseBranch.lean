import FastSpaceChooseGate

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

/-- The low branch always ends with a marker. If it is skipped, both
scratch registers are restored before the high branch. -/
def pick (L : ℕ) (u v : Code) :=
  test L ⋆ₘ .guard 4 (u ⋆ₘ mark) ⋆ₘ switch ⋆ₘ .guard 4 (clear ⋆ₘ v)

theorem pickLen (L : ℕ) (u v : Code) :
    (pick L u v).len = L+10+u.len+v.len := by
  simp only [pick,test,mark,switch,clear,Code.len,Block.len,length]
  omega

theorem small (hs : (s 0).val = N) (hl : L < 2^w) (hw : 0 < w) (hn : N < L)
    (hu : Run m u (staged s (wrap w 1)) M t T k) :
    Run m (pick L u v) s M (staged t 0) T (L+8+k) := by
  have a := compare (m := m) M hs hl
  rw [ite_eq_left hn] at a
  have b : Run m (.guard 4 (u ⋆ₘ mark)) (staged s (wrap w 1)) M
      (staged t (wrap w 1)) T (1+(k+2)) :=
    .take (one hw) (hu.seq (flag ..))
  have c : Run m (.guard 4 (clear ⋆ₘ v)) (staged t 0) T (staged t 0) T 1 :=
    .skip rfl
  rw [show L+8+k = L+3+(1+(k+2)+(1+1)) by omega]
  exact a.seq (b.seq ((no ..).seq c))

theorem large (hs : (s 0).val = N) (hl : L < 2^w) (hw : 0 < w) (hn : L ≤ N)
    (h : s 4 = 0) (g : s 5 = 0) (hv : Run m v s M t T k) :
    Run m (pick L u v) s M t T (L+8+k) := by
  have a := compare (m := m) M hs hl
  rw [ite_eq_right (not_lt.mpr hn),wrapEq,Nat.cast_zero] at a
  have b : Run m (.guard 4 (u ⋆ₘ mark)) (staged s 0) M (staged s 0) M 1 :=
    .skip rfl
  have c : Run m (.guard 4 (clear ⋆ₘ v)) (staged s (wrap w 1)) M t T (1+(2+k)) :=
    .take (one hw) ((restore M h g).seq hv)
  rw [show L+8+k = L+3+(1+(1+(1+(2+k)))) by omega]
  exact a.seq (b.seq ((yes ..).seq c))

end Choose
end Cells.Service

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
