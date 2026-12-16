import FastFarCore
import FastPoleArithmetic
import FastTransferPile
namespace Rectangles.Analysis.Digits.Fast.TransferWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits RoundRaw powSmall vector rounding)
open Tensor (Cap)
open WidthProof (factor nodeWidth)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ factor Direct.sources NodeEval.nodes
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool} {C : ChildZ}

theorem modulus (hn : 2^32 ≤ N) (hs : Size N L) : Scalar L (Short.modulus N) := by
  have hh : grid N ≤ 4*N := (gridBounds N (by omega)).2.1
  have hc : Cap (4*N) L := (Tensor.capFour.times (show Cap N (precision N) from precisionBound N)).enlarge
    (by have := hs.prec; omega)
  have he : Short.modulus N = (grid N:ℤ) := by simp [Short.modulus,grid]
  rw [he,Scalar,CyclicRow.Width.Small,abs_of_nonneg (by positivity)]
  exact_mod_cast (show grid N ≤ 2^L from hh.trans hc)

theorem abscissa (hn : 2^32 ≤ N) (hs : Size N L) (s d : ℕ) : Scalar L (absc N s d) :=
  abscissaFrom (modulus hn hs) s d

theorem evaluation (hn : 2^32 ≤ N) (hs : Size N L) (s d : ℕ)
    {v : Coeffs} (hv : CoeffOK (2^(10*L)) v) : EvalOK N L s d v :=
  evaluationFrom (modulus hn hs) hs.room s d hv

theorem combined (hn : 2^32 ≤ N) (hs : Size N L) (s : ℕ)
    {x : Pile} (hv : PileOK (2^(10*L)) x) :
    Vec (2^(191*L)*x.length) (Level.combine N s x).data :=
  combinedFrom (modulus hn hs) hs.room s hv
