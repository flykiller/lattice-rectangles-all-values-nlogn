import FastPoleArithmetic
import FastOperandReport
namespace Rectangles.Analysis.Digits.Fast.TransferWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits RoundRaw powSmall vector rounding)
open Tensor (Cap)
open WidthProof (factor nodeWidth)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ factor Direct.sources NodeEval.nodes
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool} {C : ChildZ}

variable {x y : VecZ}

def mat (A : ℕ → Weights) :=
  ∑ j : I, ((A j.val).den + ∑ i : I, ((A j.val).num i).natAbs)
attribute [local irreducible] mat Transfer.line

noncomputable def slope (M : ℕ) := factor + M + 32

structure Size (N L : ℕ) : Prop where
  prec : precision N+6 ≤ L
  room : 32 ≤ L
  node : nodeWidth N ≤ L
  scale : coeffBits N+2 ≤ L
  bits : Direct.bits N ≤ L
  matrix : Cap (mat Transfer.line) L

theorem size (hn : 2^32 ≤ N) (M : ℕ) (hM : mat Transfer.line ≤ 2^M) :
    Size N (slope M*precision N) := by
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have hc := WidthProof.sizes hn
  have hx := hc.node
  have he := hc.prec
  have hm := Nat.le_mul_of_pos_right M hp
  unfold slope
  rw [add_mul,add_mul]
  constructor
  · omega
  · omega
  · omega
  · unfold nodeWidth at hx
    rw [Direct.bitsEq,nodeBits] at hx
    omega
  · unfold nodeWidth at hx; omega
  · exact Tensor.Cap.enlarge (i:=M) hM (by omega)

theorem matrixAux (A : ℕ → Weights) (hh : Cap (mat A) L) (j : I) :
    Cap (A j.val).den L ∧ ∀ i : I, Scalar L ((A j.val).num i) := by
  have he : (A j.val).den + ∑ i : I, ((A j.val).num i).natAbs ≤ mat A := by
    unfold mat
    exact single_le_sum (f:=fun a : I => (A a.val).den + ∑ i : I, ((A a.val).num i).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
  refine ⟨le_trans (Nat.le_add_right ..) (he.trans hh),?_⟩
  intro i
  have hi := single_le_sum (f:=fun i : I => ((A j.val).num i).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [Scalar,CyclicRow.Width.Small,← Int.natCast_natAbs]
  exact_mod_cast hi.trans ((Nat.le_add_left _ _).trans (he.trans hh))

theorem matrixSize (hs : Size N L) (j : I) :
    0 < (Transfer.line j.val).den ∧ Cap (Transfer.line j.val).den L ∧
      ∀ i : I, Scalar L ((Transfer.line j.val).num i) :=
  ⟨linePos _,matrixAux _ hs.matrix j⟩
