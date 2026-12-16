import FastInterpReady
namespace Rectangles.Analysis.Digits.Fast.InterpWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits powSmall)
open Tensor (Cap)
open TransferWidth
open Series (Fraction)
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources LeafBank.material RegData.vector
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool}
open Tensor (capOne capTwo capFour)
open Online
variable {z : Row}
attribute [local irreducible] CyclicRow.build tables digits

abbrev MulOp := ℤ × ℤ
def four (u v : VecZ) : List MulOp :=
  [(u.1,v.1),(u.2,v.2),(u.1,v.2),(u.2,v.1)]
def reals (d : ℤ) (n : ℕ) : List MulOp := List.ofFn fun j : Fin n => (d^j.val,d)
def complexes (u : VecZ) (n : ℕ) : List MulOp :=
  (List.ofFn fun j : Fin n => four (Interp.powZ u j.val) u).flatten

def schedule (x : Fraction) (A : Interp.MatrixZ n) (v : Fin n → VecZ) (j : Fin n) : List MulOp :=
  let u := (x.re,x.im)
  let t := Interp.dot n v (A j)
  let y := Interp.powZ u j.val
  let z := times t y
  let r := x.den^(n-j.val)
  (List.ofFn fun i : Fin n => four (v i) (A j i)).flatten ++
  complexes u j.val ++ reals x.den (n-j.val) ++ four t y ++ [(z.1,r),(z.2,r)]

def operations (a b : ℕ) (x : Fraction) (A : Interp.MatrixZ n) (v : Fin n → VecZ) : List MulOp :=
  (List.ofFn (schedule x A v)).flatten ++ reals x.den n ++
    [(x.den^n,(n:ℤ)),(2^(b+a),x.den^n*n)]

def upper (n : ℕ) := n*(8*n+6)+n+2

theorem flatLength {α : Type} (g : Fin n → List α) :
    (List.ofFn g).flatten.length = ∑ i, (g i).length := by
  rw [List.length_flatten,List.map_ofFn,Fin.sum_ofFn]
  rfl

theorem termCount (x : Fraction) (A : Interp.MatrixZ n) (v : Fin n → VecZ) (j : Fin n) :
    (schedule x A v j).length = 4*n+4*j.val+(n-j.val)+6 := by
  simp only [schedule,complexes,reals,List.length_append,flatLength,List.length_ofFn,
    four,List.length_cons,List.length_nil,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

theorem count (a b : ℕ) (x : Fraction) (A : Interp.MatrixZ n) (v : Fin n → VecZ) :
    (operations a b x A v).length ≤ upper n := by
  have hc : ∑ j : Fin n, (schedule x A v j).length ≤ n*(8*n+6) := by
    refine le_trans (sum_le_sum (g:=fun _ => 8*n+6) ?_) (by simp)
    intro j _
    rw [termCount]
    change _ ≤ 8*n+6
    omega
  simp only [operations,upper,List.length_append,flatLength,reals,List.length_ofFn,
    List.length_cons,List.length_nil]
  omega

def SafeOps (L : ℕ) (s : List MulOp) := ∀ t ∈ s, Scalar L t.1 ∧ Scalar L t.2
theorem appendOps {u v : List MulOp} (h : SafeOps L u) (k : SafeOps L v) : SafeOps L (u++v) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (h t) (k t)
theorem flatOps {g : Fin n → List MulOp} (h : ∀ i, SafeOps L (g i)) :
    SafeOps L (List.ofFn g).flatten := by
  intro t ht
  obtain ⟨l,hl,ht⟩ := List.mem_flatten.mp ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  exact h i t ht
theorem fourOps {x y : VecZ} (h : VectorFits L x) (g : VectorFits L y) : SafeOps L (four x y) := by
  intro t ht
  simp only [four,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ⟨h.1,g.1⟩
  · exact ⟨h.2,g.2⟩
  · exact ⟨h.1,g.2⟩
  · exact ⟨h.2,g.1⟩
theorem powOps {x : ℤ} (h : Scalar e x) (hb : e*n ≤ L) (he : e ≤ L) :
    SafeOps L (reals x n) := by
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact ⟨(TransferWidth.power h i.val).up ((Nat.mul_le_mul_left _ i.isLt.le).trans hb),h.up he⟩
