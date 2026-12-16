import FastPoleConvert
import FastPoleArithmetic
namespace Rectangles.Analysis.Digits.Fast.InterpWidth
open Line Line.Fixed Level Transfer Finset
open CyclicRow.Width (VectorFits powSmall)
open Tensor (Cap)
open TransferWidth
open Series (Fraction)
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool}

theorem cmul {x y : VecZ} (hx : VectorFits e x) (hy : VectorFits f y) :
    VectorFits (e+f+1) (times x y) :=
  ⟨(hx.1.prod hy.1).diff (hx.2.prod hy.2),(hx.1.prod hy.2).sum (hx.2.prod hy.1)⟩

theorem cpow {x : VecZ} (hx : VectorFits e x) (j : ℕ) :
    VectorFits ((e+1)*j) (Interp.powZ x j) := by
  induction j with
  | zero => exact ⟨one _,zero _⟩
  | succ k ih =>
    rw [Interp.powZ,Nat.mul_succ,← add_assoc]
    exact cmul ih hx

variable {x : Fraction} {A : Interp.MatrixZ n} {v : Fin n → VecZ}
def term (x : Fraction) (A : Interp.MatrixZ n) (v : Fin n → VecZ) (j : Fin n) :=
  scaled (times (Interp.dot n v (A j)) (Interp.powZ (x.re,x.im) j.val)) (x.den^(n-j.val))
structure Trace (n L a b : ℕ) (x : Fraction) (A : Interp.MatrixZ n) (v : Fin n → VecZ) : Prop where
  inputs : Fr L x
  product : ∀ i j, VectorFits (L+L+1) (times (v i) (A j i))
  partialDot : ∀ j (S : Finset (Fin n)), VectorFits (3*L+1) (∑ i ∈ S, times (v i) (A j i))
  numerator : ∀ j ≤ n, VectorFits ((L+1)*j) (Interp.powZ (x.re,x.im) j)
  denominator : ∀ j ≤ n, Scalar (L*j) (x.den^j)
  terms : ∀ j, VectorFits (3*L+1+(L+1)*n) (term x A v j)
  sums : ∀ S : Finset (Fin n), VectorFits (width n L) (∑ j ∈ S, term x A v j)
  result : Fr (width n L) (Interp.evaluate n a b x A v)

theorem evaluator (hn : 0 < n) (hc : Cap n L) (ha : a ≤ L) (hb : b ≤ L)
    (hx : Fr L x) (hA : ∀ j i, VectorFits L (A j i)) (hv : ∀ i, VectorFits L (v i)) :
    Trace n L a b x A v := by
  have hc' (S : Finset (Fin n)) : Cap S.card L :=
    (card_le_univ S).trans (by rw [Fintype.card_fin]; exact hc)
  have hp (i j) := cmul (hv i) (hA j i)
  have hd (j) (S : Finset (Fin n)) : VectorFits (3*L+1) (∑ i ∈ S, times (v i) (A j i)) :=
    widen (vectorSum S _ (fun i => hp i j) (hc' S)) (by omega)
  have hz : VectorFits L (x.re,x.im) := ⟨hx.re,hx.im⟩
  have ht (j : Fin n) : VectorFits (3*L+1+(L+1)*n) (term x A v j) := by
    have hh : VectorFits (3*L+1) (Interp.dot n v (A j)) := by
      rw [Interp.dot,Fin.sum_ofFn]; exact hd j univ
    apply widen (TransferWidth.scale (cmul hh (cpow hz j.val)) (TransferWidth.power hx.den (n-j.val)))
    rw [Nat.mul_sub,add_mul,add_mul,one_mul,one_mul]
    have := Nat.mul_le_mul_left L j.isLt.le
    omega
  have hs (S : Finset (Fin n)) : VectorFits (width n L) (∑ j ∈ S, term x A v j) :=
    widen (vectorSum S _ ht (hc' S)) (by unfold width; omega)
  refine ⟨hx,hp,hd,fun j _ => cpow hz j,fun j _ => TransferWidth.power hx.den j,ht,hs,?_⟩
  have hr : VectorFits (width n L) (Interp.raw n x A v) := by
    rw [Interp.raw,Fin.sum_ofFn]; exact hs univ
  refine ⟨hr.1,hr.2,?_,?_⟩
  · simp only [Interp.evaluate,Transfer.ratio,Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg hx.pos.le]
    exact ((powSmall (b+a)).prod ((TransferWidth.power hx.den n).prod (smallNat hc))).up
      (by unfold width; rw [add_mul,one_mul]; omega)
  · have := hx.pos
    simp only [Interp.evaluate,Transfer.ratio,Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg hx.pos.le]
    positivity
