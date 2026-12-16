import FastRootBank
import FastTransferReport
namespace Rectangles.Analysis.Digits.Fast.RootBank
open Line Line.Fixed Safe Far Level Single
open Nodal (orders)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W : ℕ} {w p : Bool}
open Tensor (Cap)
open CyclicRow.Width (VectorFits Small)
open Rectangles.Paper (Word Runs State)
open CyclicRow.Ram (PerformsProduct productRuns roundBlock roundBlockSpec Holds output program decoded phaseProgram inputs)

def prec (N : ℕ) := needed N (Single.bits N.sqrt (coeffBits N+7))+extra 3

theorem limit (hn : 2^32 ≤ N) : prec N + extra 3 ≤ 256*precision N := by
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have hc : Cap N (precision N) := precisionBound N
  have h1 := ((show Cap N.sqrt (precision N) from (Nat.sqrt_le_self N).trans hc).plus Tensor.capOne).extraBound
  have h2 : Cap 2 1 := by unfold Cap; decide
  have hq := h2.times hc
  have h3 := (((Tensor.capOne.times hq).plus hq).plus Tensor.capOne).extraBound
  have h4 := ((Tensor.capOne.plus hq).plus Tensor.capOne).extraBound
  have h5 := ((h2.times hq).times hq).extraBound
  have h6 := coeffLinear (show 2 ≤ N by omega)
  have h7 := (show Cap 3 2 from by unfold Cap; decide).extraBound
  unfold prec needed Single.bits
  dsimp only
  omega

theorem numSeeds (m : ℕ) : stride m + height m ≤ 2*(m.sqrt+1) := by
  have hh : m/stride m < stride m :=
    (Nat.div_lt_iff_lt_mul (by unfold stride; omega)).mpr (Nat.lt_succ_sqrt m)
  unfold height
  unfold stride at *
  omega

theorem seedBound (hn : 2^32 ≤ N) :
    (stride (denominator N)+height (denominator N))*precision N ≤ 24*N := by
  have hd : denominator N ≤ 4*N := (gridBounds N (by omega)).2.1
  have hs : (denominator N).sqrt < 2*(N.sqrt+1) := by
    apply Nat.sqrt_lt.mpr
    nlinarith [Nat.lt_succ_sqrt N]
  have hp : precision N ≤ 2*(N.sqrt+1) := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [mul_comm,pow_mul,sq]
    have hx : N.sqrt+1 < 2^(N.sqrt+1) := Nat.lt_two_pow_self
    nlinarith [Nat.lt_succ_sqrt N]
  have he := Nat.mul_le_mul (numSeeds (denominator N)) hp
  have hl := Nat.mul_le_mul_right (2*(N.sqrt+1)) (show 2*((denominator N).sqrt+1) ≤ 4*(N.sqrt+1) by omega)
  refine (he.trans hl).trans ?_
  have h : 2*N.sqrt+1 ≤ 2*N := by nlinarith [Nat.sqrt_le N]
  nlinarith [Nat.sqrt_le N]
