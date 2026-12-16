import FastPrepFirstProgram

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World World.Directory
namespace Initial
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt Radial.points


attribute [local irreducible] extent words layout common

theorem headerStage :
    ∃ L B, ∀ a ≥ B, ∃ program C, ∀ N, 2^32 ≤ N → L ≤ N →
      ∀ m, extent N ≤ m → m ≤ 2^(a*precision N) →
      Fits program N (a*precision N) m ∧
      ∃ (st : State (a*precision N)) (j b : ℕ),
        Runs program m (init (a*precision N) N) st j b ∧
        j ≤ C*(N+1)*precision N ∧ b ≤ 6*a*C*(N+1)*precision N^2 ∧
        ArithmeticTables m N (digitBits N) st.mem ∧ HeaderStored N st.mem := by
  obtain ⟨L,B,t⟩ := runHeader
  refine ⟨L,B,?_⟩
  intro a ha
  obtain ⟨program,C,u⟩ := t a ha
  refine ⟨program,C,?_⟩
  intro N hn hl m hm hw
  obtain ⟨hf,st,j,b,hj,ht,hb,hp⟩ := u N hn hl m hm hw
  exact ⟨hf,st,j,b,hj,ht,bitBound rfl hb ht,hp⟩

end Initial
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
