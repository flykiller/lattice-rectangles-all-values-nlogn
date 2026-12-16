import FastRadialNodes
import FastRadialReport
namespace Rectangles.Analysis.Digits.Fast.RadialNode
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
open NodeEval Direct _root_.Rectangles.Analysis.Tree
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k : ℕ} {w p : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources
  LeafBank.material Box.model Regular.samples

open Tensor (Cap)
def height (N : ℕ) := need N (Direct.bits N+7)

theorem heightBound (hn : 2^32 ≤ N) : height N ≤ 2*(WidthProof.factor*precision N) := by
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have hc : Cap N (precision N) := precisionBound N
  have h1 := ((show Cap N.sqrt (precision N) from (Nat.sqrt_le_self N).trans hc).plus Tensor.capOne).extraBound
  have h2 : Cap 2 1 := by unfold Cap; decide
  have hq := h2.times hc
  have h3 := (((Tensor.capOne.times hq).plus hq).plus Tensor.capOne).extraBound
  have h4 := ((Tensor.capOne.plus hq).plus Tensor.capOne).extraBound
  have h5 := ((h2.times hq).times hq).extraBound
  have h7 := (show Cap 3 2 from by unfold Cap; decide).extraBound
  have hx := (WidthProof.sizes hn).node
  have hf : 8192 ≤ WidthProof.factor := by
    unfold WidthProof.factor
    iterate 7 apply le_trans _ (Nat.le_add_right _ _)
    exact (by decide : 8192 ≤ 10000)
  have hl := Nat.mul_le_mul_right (precision N) hf
  unfold WidthProof.nodeWidth at hx
  unfold height need Single.needed Single.bits
  dsimp only
  omega

def Installed (N W : ℕ) :=
  let Z := RadialNode.cache N (Direct.bits N+7)
  Z.size = N.sqrt+1 ∧ ∀ i ≤ N.sqrt, Radial.Computes N W (height N) i (Z.getD i 0)

theorem heightRoom {H F L W P : ℕ} (hp : 0 < P) (hh : H ≤ 2*F)
    (he : F ≤ L) (hl : 32*P ≤ L) (hz : 2*(200*L)+2 ≤ W) :
    22 * max H (256*P) + 1800 ≤ W := by
  omega

theorem installed {W M : ℕ} (hn : 2^32 ≤ N)
    (hw : TransferWidth.Fits N W (TransferWidth.budget orders (TransferWidth.slope M*precision N))) :
    Installed N W := by
  have hf := RootBank.wide (A:=M) hw rfl
  have hh := heightBound hn
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have hc : WidthProof.factor ≤ TransferWidth.slope M := by
    unfold TransferWidth.slope
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have he := Nat.mul_le_mul_right (precision N) hc
  have hz : 2*(200*(TransferWidth.slope M*precision N))+2 ≤ W :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right _
      (TransferWidth.leafCost orders (TransferWidth.slope M*precision N)))) 2).trans hw.1
  have hl := Nat.mul_le_mul_right (precision N)
    (show 32 ≤ TransferWidth.slope M from Nat.le_add_left _ _)
  have he' := heightRoom hp hh he hl hz
  unfold Installed
  intro Z
  constructor
  · simp only [Z,RadialNode.cache,Single.makeColumn,Array.size_ofFn]
  · intro i hi
    rw [show Z = Single.makeColumn (N.sqrt+1) (height N) (Radial.direct N) from rfl,
      Single.columnEq _ _ _ (Nat.lt_succ_of_le hi)]
    exact Radial.computeAt hn hf hi (R:=max (height N) (256*precision N))
      (le_max_left _ _) (le_max_right _ _) he'
