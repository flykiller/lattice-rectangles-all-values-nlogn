import FastSpaceShortOutput

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k B C D K L R : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Service
open Line Line.Fixed RegularCount Tensor World World.Directory Setup Setup.SeriesWork
attribute [local irreducible] Directory.words Relocate.limit

namespace ShortRange
variable {u v : Code} {t : Bank w}

def blank (w : ℕ) : Mem w := output (fun _ ↦ wrap w 0)

theorem denominator (w : ℕ) (v p : Bool) : blank w (T06.offset v p+4) = wrap w 1 := by
  cases v <;> cases p <;> rfl

theorem numerator (w : ℕ) (v p : Bool) (hi : i < 4) :
    blank w (T06.offset v p+i) = wrap w 0 := by
  interval_cases i <;> cases v <;> cases p <;> rfl

theorem value {st : State w} (h : st.mem = blank w) (v p : Bool) :
    T06.value st (T06.offset v p) = 0 := by
  have he (i : ℕ) (hi : i < 4) : (st.mem (T06.offset v p+i)).val = 0 := by
    rw [h,numerator w v p hi,wrapEq,Nat.cast_zero]
    rfl
  have h0 : (st.mem (T06.offset v p)).val = 0 := he 0 (by decide)
  simp only [T06.value,h0,he 1 (by decide),he 2 (by decide),he 3 (by decide),
    sub_self,mul_zero,add_zero,zero_div]

noncomputable def error (N s l r : ℕ) (v p : Bool) : ℝ :=
  ‖T06.sum N s l r v p‖^8 * (N:ℝ)^(if v then 19 else 23 : ℕ)

theorem accurate {st : State w} (hw : 0 < w) (h : st.mem = blank w) {s l r : ℕ}
    (hc : ∀ v p, error N s l r v p ≤ (C : ℝ)) :
    T06.accurate C N s l r st := by
  intro v p
  refine ⟨?_,fun _ ↦ value h v p,?_⟩
  · rw [h,denominator,wrapEq,Nat.cast_one,oneVal hw]
    decide
  · rw [value h,zero_sub,norm_neg]
    exact hc v p

end ShortRange
end Cells.Service

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
