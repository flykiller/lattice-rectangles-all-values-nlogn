import FastReapExact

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

noncomputable def memory (N : ℕ) := Arena.endAt Answers.solved N
def machine (u : Fragment) (a c : ℕ) := boot ⋆ₘ u.code a c
def time (u : Fragment) (a c : ℕ) := 114+u.cost a c

def executes (v : Code) (C N w : ℕ) :=
  ∃ (t : Bank w) (T : Mem w) (j : ℕ),
    Run (memory N) v (init w N).reg (init w N).mem t T j ∧
    j+1 ≤ C*(N+1)*precision N ∧ Exit.correct N T

structure Large (u : Fragment) (c K L B : ℕ) : Prop where
  threshold : 2^32 ≤ L
  width : K+1 ≤ B
  space : ∀ N, L ≤ N → memory N+9 ≤ K*(N+1)
  valid : ∀ a ≥ B, ∀ N, L ≤ N →
    Fits (machine u a c).program N (a*precision N) (memory N)
  run : ∀ a ≥ B, ∀ N, L ≤ N →
    executes (machine u a c) (time u a c) N (a*precision N)

theorem large : ∃ (u : Fragment) (c K L B : ℕ), Large u c K L B := by
  obtain ⟨u,L,C,t⟩ := Exit.continuation
  obtain ⟨K,hk⟩ := Arena.endBound Answers.assembled.bound
  let c := C+1
  obtain ⟨B,hb⟩ := Initial.codeRoom u c
  let D := max (max B (K+1)) 14
  refine ⟨u,c,K,max L (2^32),D,le_max_right ..,by unfold D;omega,
    fun N hn ↦ hk N ((le_max_right ..).trans hn),?_,?_⟩
  · intro a ha N hn
    have hl : 2^32 ≤ N := (le_max_right ..).trans hn
    obtain ⟨hd,hb⟩ := hb a (by unfold D at ha;omega)
    have hw := (hk N hl).trans (Arena.enoughSpace (a:=a) (by unfold D at ha;omega) N)
    have hf := Arena.floor Answers.solved N
    unfold divisionSpace at hf
    unfold memory
    apply Code.fits (u:=machine u a c) _ _ _ (hb N hl) <;> omega
  · intro a ha N hn
    have hl : 2^32 ≤ N := (le_max_right ..).trans hn
    have hh : L ≤ N := (le_max_left ..).trans hn
    obtain ⟨hd,_⟩ := hb a (by unfold D at ha;omega)
    have hw := (hk N hl).trans (Arena.enoughSpace (a:=a) (by unfold D at ha;omega) N)
    have ha' : 14 ≤ a := (le_max_right ..).trans ha
    have hz : Size N (a*precision N) a c := ⟨hl,Nat.succ_pos _,hd,rfl⟩
    exact joined hl (by omega : 2 ≤ a) rfl (Arena.floor Answers.solved N) (by unfold memory;omega)
      (t hh (Nat.le_succ C) ha' hz le_rfl)
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
