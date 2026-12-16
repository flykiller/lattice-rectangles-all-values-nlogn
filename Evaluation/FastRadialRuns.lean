import FastRadialProgram
import FastRadialBank
namespace Rectangles.Analysis.Digits.Fast.Radial
open Line Line.Fixed Line.ZTransform Seeds
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W n : ℕ} {w p : Bool}

open Safe
open CyclicRow.Ram (radiusProgram inputs radiusExecute radiusFits ticksBound decoded PerformsProduct productRuns)
open Rectangles.Paper (Word Runs State Fits)
def Computes (N W H i : ℕ) (u : VecZ) :=
  let d := den N
  let j := index N i
  PerformsProduct N W (↑(2*precision N+69:ℕ)) (i:ℤ) ∧
  Fits radiusProgram N W N ∧
  CyclicRow.Width.VectorFits (H+3) u ∧
  ‖unpack H u - safePoint N 0 ^ i‖ ≤ stepSize H ∧
  ∀ (s : CyclicRow.Ram.Bank W) (mem : ℕ → Word W),
    ∃ (t : State W) (k b : ℕ), Runs radiusProgram N (⟨0,s,inputs W H d j mem⟩ : State W) t k b ∧
      k ≤ 128*W^2+2 ∧ b ≤ 6*W*(128*W^2+2) ∧ t.mem = inputs W H d j mem ∧
      CyclicRow.Ram.output t.reg = u

theorem computeAt (hn : 2^32 ≤ N) (hw : 8192*precision N ≤ W)
    (hi : i ≤ N.sqrt) (hh : H ≤ R) (hl : 256*precision N ≤ R) (he : 22*R+1800 ≤ W) :
    Computes N W H i ((direct N i).eval H) := by
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have hc := indexLt hn hi
  have ht := RootBank.space hn hw
  have hd : den N ≤ 2^(256*precision N) := by
    have hg : grid N ≤ 4*N := (gridBounds N (by omega)).2.1
    have h : Tensor.Cap 36 6 := by unfold Tensor.Cap; decide
    exact (show den N ≤ 36*N by unfold den; omega).trans
      ((h.times (show Tensor.Cap N (precision N) from precisionBound N)).enlarge (by omega))
  have hz : CyclicRow.Width.Small (256*precision N) ((↑(2*precision N+69:ℕ):ℤ)*i) := by
    rw [← Int.natCast_mul]
    exact TransferWidth.smallNat (show Tensor.Cap (index N i) _ from hc.le.trans hd)
  have hg := directGood (by omega : 2 ≤ N) hc
  have ho := CyclicRow.Width.outOf hg (show Tensor.Cap (direct N i).bound 0 from Tensor.capOne)
    (w:=H) (B:=H) (by omega)
  have hv := CyclicRow.Width.vector ho.2.2 le_rfl
  refine ⟨productRuns hn ht hz (by omega),radiusFits ht (by omega),hv,hg.accurate _,?_⟩
  intro s mem
  have hd' := hd.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hl)
  obtain ⟨t,k,b,hr,hk,hm,hu⟩ := radiusExecute s (inputs W H (den N) (index N i) mem)
    (H:=H) rfl rfl rfl (show 3 ≤ N by omega) hc (by omega) hd' hh he
  have hu' : k ≤ 128*W^2+2 := hk.trans (Nat.add_le_add_right (ticksBound hh he) _)
  refine ⟨t,k,b,hr,hu',(Rectangles.Paper.runBound (by omega) hr).trans
    (Nat.mul_le_mul_left _ hu'),hm,?_⟩
  change CyclicRow.Ram.Holds t.reg ((direct N i).eval H) at hu
  rw [CyclicRow.Ram.output,hu.1,hu.2,decoded hv.1 (by omega),decoded hv.2 (by omega)]

theorem computes (hn : 2^32 ≤ N) (hw : 8192*precision N ≤ W)
    (hi : i ≤ N.sqrt) (hh : H ≤ 256*precision N) :
    Computes N W H i ((direct N i).eval H) := by
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  exact computeAt hn hw hi hh le_rfl (by omega)
