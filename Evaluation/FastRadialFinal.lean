import FastRadialRoute
import FastRadialCache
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

open TransferWidth (Routed)
def cost (N W : ℕ) := Radial.both N W + 4*Radial.work N W

def Correct (N : ℕ) :=
  ∀ s l r : ℕ, s < grid N → 1 ≤ l → r ≤ N.sqrt → ∀ w p : Bool,
    let a := Direct.query (RadialNode.prepare N) s l r w p
    0 < a.den ∧ (l > r → Series.val a = 0) ∧
    ‖Series.val a - Rectangles.Paper.T06.sum N s l r w p‖^8 *
      (N:ℝ)^(if w then 19 else 23 : ℕ) ≤ 1


theorem uniform :
    ∃ M code A B C, 0 < A ∧ CyclicRow.Ram.Tape.Gen.Sim orders code A B C ∧
    ∀ N, 2^32 ≤ N →
      let P := precision N
      let W := A*P
      let L := TransferWidth.slope M*P
      let D := 2*(RootBank.charge A + Radial.factor A)
      WithRadialTable.Rectangles.Analysis.Digits.Fast.TransferWidth.Verified orders N C L W ∧ TransferWidth.Charges N (TransferWidth.slope M) A P ∧
      Correct N ∧ Installed N W ∧ RootBank.Seeds N W ∧
      (∀ w p, Radial.Column N W (Direct.select (RadialNode.prepare N) w p).points) ∧
      (∀ s l r, s < grid N → r ≤ N.sqrt → ∀ w p,
        Routed N L s l r p (Direct.select (RadialNode.prepare N) w p)) ∧
      (∀ e ≤ 8*(256*P+3)+35, TransferWidth.Fits N W e) ∧
      cost N W ≤ D*N*P ∧ cost N W*(6*W) ≤ (6*A*D)*N*P^2 := by
  obtain ⟨M,code,A,B,C,hA,hp,hv⟩ :=
    WithRadialTable.Rectangles.Analysis.Digits.Fast.Radial.uniform
  refine ⟨M,code,A,B,C,hA,hp,?_⟩
  intro N hn P W L D
  obtain ⟨hs,hc,ha,hz,hr,ht,he,hb,_⟩ := hv N hn
  have hw : TransferWidth.Fits N W (TransferWidth.budget orders L) := hs.2.2.2.2.1 _ le_rfl
  have h1 : cost N W ≤ 2*Radial.both N W := by
    unfold cost Radial.both
    omega
  have h2 : cost N W ≤ D*N*P := by
    unfold D
    rw [mul_assoc 2,mul_assoc 2]
    exact h1.trans (Nat.mul_le_mul_left 2 hb)
  exact ⟨hs,hc,ha,installed (M:=M) hn hw,hz,hr,ht,he,h2,
    (Nat.mul_le_mul_right _ h2).trans (le_of_eq (by unfold W; ring))⟩
