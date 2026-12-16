import FastReapLarge

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Reap
open Ledger Ledger.Strand Safe
open Finset Rectangles.Sieve Rectangles.FastSieve Brush
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

def Halted (p : Program) (m C N a : ℕ) :=
  let w := a*precision N
  Fits p N w m ∧
  ∃ (st : State w) (j b : ℕ), Runs p m (init w N) st j b ∧
    Rectangles.Paper.Exact N st ∧ j ≤ C*(N+1)*precision N ∧
    b ≤ 6*a*C*(N+1)*precision N^2

theorem positive (N : ℕ) : 0 < memory N := by
  have hh : divisionSpace N ≤ memory N := Arena.floor _ _
  unfold divisionSpace at hh
  omega

theorem stopped {v : Code} (ha : 0 < a) (hm : 0 < m)
    (hf : Fits v.program N (a*precision N) m)
    {t : Bank (a*precision N)} {V : Mem (a*precision N)}
    (hr : Run m v (init (a*precision N) N).reg (init (a*precision N) N).mem t V j)
    (ht : j+1 ≤ C*(N+1)*precision N) (hz : Exit.correct N V) :
    Halted v.program m C N a := by
  obtain ⟨b,hb,hb'⟩ := hr.finish hm (Nat.mul_pos ha (precisionPos N))
  exact ⟨hf,_,_,_,hb,hz,ht,bitBound rfl hb' ht⟩

theorem Large.halted {u : Fragment} {B : ℕ} (h : Large u c K L B) (ha : B ≤ a) (hn : L ≤ N) :
    Halted (machine u a c).program (memory N) (time u a c) N a := by
  obtain ⟨t,T,j,hr,ht,hz⟩ := h.run a ha N hn
  exact stopped (by have := h.width;omega) (positive N) (h.valid a ha N hn) hr ht hz

theorem verified : ∃ (u : Fragment) (c K L B : ℕ), Large u c K L B ∧
    ∀ a ≥ B, ∀ N, L ≤ N →
      Halted (machine u a c).program (memory N) (time u a c) N a ∧
      memory N+9 ≤ K*(N+1) := by
  obtain ⟨u,c,K,L,B,h⟩ := large
  exact ⟨u,c,K,L,B,h,fun _ ha N hn ↦ ⟨h.halted ha hn,h.space N hn⟩⟩
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
