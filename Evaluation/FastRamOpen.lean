import FastRamHeader

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b off a N i k : ℕ} {s : Bank w} {M : Mem w}

-- Input registers 0,1,2 contain N and the two operands.
def startOpen : Block := .one 4 ▷ .op .add 7 0 4
def afterStart (s : Bank w) (M : Mem w) (N : ℕ) :=
  gate (set (set s 6 (M N)) 4 (wrap w 1)) .add 7 0 4

def lastOpen : Block := .op .add 7 7 4 ▷ .op .band 0 1 1 ▷ .op .band 1 2 2
def afterOpen (u : Bank w) (M : Mem w) (N : ℕ) :=
  gate (gate (gate (set u 5 (M (N+1))) .add 7 7 4) .band 0 1 1) .band 1 2 2

def openHeader : Code :=
  (.read 6 0 ⋆ₘ .cpu startOpen) ⋆ₘ .read 5 7 ⋆ₘ .cpu lastOpen

theorem startOpenSpec (hh : Saved m N b M) (h0 : (s 0).val = N) :
    Run m (.read 6 0 ⋆ₘ .cpu startOpen) s M (afterStart s M N) M 3 ∧
      (afterStart s M N 7).val = N+1 := by
  have hr := hh.table.room
  have hf := hh.table.fits
  have h := Run.read (m:=m) s M 6 0 (by omega)
  rw [h0] at h
  refine ⟨.seq h (.cpu (.seq (.one ..) (.op ..))),?_⟩
  have he : s 0 = (N:Word w) := by rw [← h0,castVal]
  change (alu .add (s 0) (wrap w 1)).val = _
  rw [addEq,he,wrapEq,← Nat.cast_add,valNat (by omega : N+1 < 2^w)]

theorem finishOpenSpec (hh : Saved m N b M) (h7 : (s 7).val = N+1)
    (h4 : s 4 = wrap w 1) (hs : (s 6).val = b) (hb : b < w) :
    Run m (.read 5 7 ⋆ₘ .cpu lastOpen) s M (afterOpen s M N) M 4 ∧
      ProductState b (N+2) (s 1) (s 2) (afterOpen s M N 2) (afterOpen s M N) := by
  have hr := hh.table.room
  have hf := hh.table.fits
  have hp : 0 < radix b * radix b := by unfold radix; positivity
  have h := Run.read (m:=m) s M 5 7 (by omega)
  rw [h7] at h
  refine ⟨.seq h (.cpu (.seq (.op ..) (.seq (.op ..) (.op ..)))),
    hb,selfAnd _,selfAnd _,rfl,hh.mask,hs,?_⟩
  have he : s 7 = ((N+1:ℕ):Word w) := by rw [← h7,castVal]
  change (alu .add (s 7) (s 4)).val = _
  rw [addEq,he,h4,wrapEq,← Nat.cast_add]
  exact valNat (by omega)

theorem openHeaderSpec (hh : Saved m N b M) (h0 : (s 0).val = N) (hb : b < w) :
    ∃ t, Run m openHeader s M t M 7 ∧ ProductState b (N+2) (s 1) (s 2) (t 2) t := by
  obtain ⟨h,h7⟩ := startOpenSpec hh h0
  obtain ⟨he,hp⟩ := finishOpenSpec hh h7 rfl hh.shift hb
  exact ⟨_,.seq h he,hp⟩

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
