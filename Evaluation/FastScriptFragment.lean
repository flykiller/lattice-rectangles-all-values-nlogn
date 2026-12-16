import FastCellFragment

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
open Assignment

theorem assignmentGrowth (u : Assignment) : Cubic (fun a ↦ (u.emit a).len) := by
  cases u with
  | literal k x =>
    simp only [Assignment.emit]
    exact Cubic.const _
  | binary i j k op =>
    cases op with
    | op o =>
      simp only [Assignment.emit,stepAtLen,Arithmetic.emit]
      exact Cubic.const _
    | mul =>
      obtain ⟨B,hb⟩ := (Cubic.const (i+j+k+9)).add Cubic.product
      refine ⟨B,fun a ↦ le_trans ?_ (hb a)⟩
      change (Assignment.emit a (.binary i j k .mul)).len ≤ i+j+k+9+ticks a
      rw [Assignment.emit,stepAtLen,Arithmetic.emit,← ticksEq]
      omega

theorem scriptGrowth (us : List Assignment) :
    Cubic (fun a ↦ (Assignment.program a us).len) := by
  induction us with
  | nil => exact Cubic.const 1
  | cons u us ih => exact (assignmentGrowth u).add ih

def script (us : List Assignment) : Fragment where
  code a _ := Assignment.program a us
  cost a _ := (Assignment.program a us).len
  length _ _ _ := le_rfl
  cubic _ := scriptGrowth us

theorem scriptWorks (g : Size N w a c) (h : Ready m N s M)
    {us : List Assignment} (hu : Assignment.slots us ≤ N) :
    (script us).Works a c m N s M (fun T ↦ T = Assignment.execute M us) := by
  obtain ⟨t,hr,ht,he⟩ := Assignment.programSpec h.tables h.regs g.digits.1 g.digits.2 hu
  exact ⟨_,_,_,hr,le_rfl,⟨ht,he⟩,rfl⟩

end Cells

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
