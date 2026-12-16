import FastRootScale
import FastRootProgram
namespace Rectangles.Analysis.Digits.Fast.RootBank
open Line Line.Fixed Safe Far Level Single
open Nodal (orders)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W : ℕ} {w p : Bool}
open Tensor (Cap)
open CyclicRow.Width (VectorFits Small)
open Rectangles.Paper (Word Runs State)
open scoped Fin.CommRing
open CyclicRow.Ram (PerformsProduct productRuns roundBlock roundBlockSpec Holds output program decoded phaseProgram inputs)

open Rectangles.Paper (Fits)
open CyclicRow.Ram (pairProgram pairFits runPair)
def SeedRun (N W m t i : ℕ) (u : VecZ) :=
  VectorFits (256*precision N+3) u ∧
  Fits phaseProgram N W N ∧
  ∀ (s : CyclicRow.Ram.Bank W) (mem : ℕ → Word W),
    ∃ (z : State W) (k b : ℕ), Runs phaseProgram N (⟨0,s,inputs W t m i mem⟩ : State W) z k b ∧
      k ≤ 128*W^2 ∧ b ≤ 768*W^3 ∧ z.mem = inputs W t m i mem ∧
      CyclicRow.Ram.output z.reg = u ∧ ‖unpack t u - root m ^ i‖ ≤ stepSize t

theorem space (_hn : 2^32 ≤ N) (hw : 8192*precision N ≤ W) : N < 2^W := by
  have he : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
  exact Nat.lt_of_lt_of_le (by omega : N < 2^precision N)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem seedRun (hn : 2^32 ≤ N) (hw : 8192*precision N ≤ W)
    (hj : j < k) (hi : j*a ≤ denominator N) :
    SeedRun N W (denominator N) (prec N+extra 3) (j*a)
      ((seed (denominator N) (prec N) a k).getD j 0) := by
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have hm : 0 < denominator N := by unfold denominator; positivity
  have hs : Cap (denominator N) (256*precision N) :=
    ((show denominator N ≤ 4*N from (gridBounds N (by omega)).2.1).trans
      ((Tensor.capFour.times (show Cap N (precision N) from precisionBound N)).enlarge (by omega)))
  have ht := limit hn
  have run := fun s mem => CyclicRow.Ram.phaseRuns s mem (show 3 ≤ N by omega)
    (space hn hw) hi hm hs ht (by omega)
  rw [seed,columnEq _ _ _ hj]
  have hc : Cap (Digits.phase (denominator N) (j*a)).bound 0 := Tensor.capOne
  have ho := CyclicRow.Width.outOf (goodPhase hm (j*a)) hc (w:=256*precision N)
    (B:=prec N+extra 3) (by omega)
  refine ⟨CyclicRow.Width.vector ho.2.2 le_rfl,(run (fun _ => 0) (fun _ => 0)).1,?_⟩
  intro s mem
  obtain ⟨z,l,b,hr,hl,hb,he,hu,hv⟩ := (run s mem).2
  exact ⟨z,l,b,hr,hl,hb,he,hu,hu ▸ hv⟩

def PairRun (N W H : ℕ) (u v out : VecZ) :=
  let d := extra 3+(H+extra 3)
  CyclicRow.Width.Products (512*precision N+7) u v ∧
  Fits pairProgram N W N ∧
  ∀ (s : CyclicRow.Ram.Bank W) (mem : ℕ → Word W),
    mem 0 = (u.1:Word W) → s 5 = (u.2:Word W) → s 6 = (v.1:Word W) → s 7 = (v.2:Word W) →
    mem 1 = (d:Word W) →
    ∃ (t : State W) (j c : ℕ), Runs pairProgram N (⟨0,s,mem⟩ : State W) t j c ∧
      j ≤ 40*W+43 ∧ c ≤ 6*W*(40*W+43) ∧ t.mem = mem ∧ CyclicRow.Ram.output t.reg = out

theorem pairRun {u v : VecZ} (hn : 2^32 ≤ N) (hw : 8192*precision N ≤ W)
    (hu : VectorFits (256*precision N+3) u) (hv : VectorFits (256*precision N+3) v) :
    PairRun N W (prec N) u v (pair (prec N) u v) := by
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have ht := limit hn
  have hz := CyclicRow.Width.products hu hv (w:=512*precision N+7) (by omega)
  have hh := CyclicRow.Width.shrinkFits hz.result (b:=extra 3+(prec N+extra 3))
    (w:=512*precision N+9) (by omega) (by omega)
  exact ⟨hz,pairFits (space hn hw) (by omega),fun s mem hx hy hr hi hs =>
    runPair s mem (by omega) (by omega) hx hy hr hi hs (by omega) (by omega) hh⟩
