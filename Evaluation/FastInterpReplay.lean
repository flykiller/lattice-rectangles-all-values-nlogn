import FastInterpMachine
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

-- The second projection records scalar product calls, in evaluation order.
abbrev Log (α : Type) := α × List MulOp
def zmul (x y : ℤ) : Log ℤ := (x*y,[(x,y)])
def vmul (u v : VecZ) : Log VecZ :=
  let a := zmul u.1 v.1
  let b := zmul u.2 v.2
  let c := zmul u.1 v.2
  let d := zmul u.2 v.1
  ((a.1-b.1,c.1+d.1),a.2++b.2++c.2++d.2)
def zpow (x : ℤ) : ℕ → Log ℤ
  | 0 => (1,[])
  | k+1 =>
    let t := zpow x k
    let u := zmul t.1 x
    (u.1,t.2++u.2)
def vpow (x : VecZ) : ℕ → Log VecZ
  | 0 => ((1,0),[])
  | k+1 =>
    let t := vpow x k
    let u := vmul t.1 x
    (u.1,t.2++u.2)
def accumulate (f : Fin n → Log VecZ) : Log VecZ :=
  let xs := List.ofFn f
  ((xs.map Prod.fst).sum,(xs.map Prod.snd).flatten)
def component (x : Fraction) (A : Interp.MatrixZ n) (v : Fin n → VecZ) (j : Fin n) : Log VecZ :=
  let t := accumulate fun i => vmul (v i) (A j i)
  let y := vpow (x.re,x.im) j.val
  let r := zpow x.den (n-j.val)
  let z := vmul t.1 y.1
  let u := zmul z.1.1 r.1
  let w := zmul z.1.2 r.1
  ((u.1,w.1),t.2++y.2++r.2++z.2++u.2++w.2)
def replay (a b : ℕ) (x : Fraction) (A : Interp.MatrixZ n) (v : Fin n → VecZ) : Log Fraction :=
  let t := accumulate (component x A v)
  let d := zpow x.den n
  let z := zmul d.1 n
  let r := zmul (2^(b+a)) z.1
  (⟨t.1.1,t.1.2,r.1⟩,t.2++d.2++z.2++r.2)

theorem realEq (x : ℤ) (n : ℕ) : zpow x n = (x^n,reals x n) := by
  induction n with
  | zero => simp [zpow,reals]
  | succ k ih =>
    rw [zpow,ih,pow_succ]
    unfold reals
    rw [List.ofFn_succ',List.concat_eq_append]
    rfl
theorem complexEq (x : VecZ) (n : ℕ) : vpow x n = (Interp.powZ x n,complexes x n) := by
  induction n with
  | zero => simp [vpow,complexes,Interp.powZ]
  | succ k ih =>
    rw [vpow,ih,Interp.powZ]
    unfold complexes
    rw [List.ofFn_succ',List.concat_eq_append,List.flatten_append]
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    rfl

theorem componentSpec (x : Fraction) (A : Interp.MatrixZ n) (v : Fin n → VecZ) (j : Fin n) :
    component x A v j = (term x A v j,schedule x A v j) := by
  simp only [component,accumulate,List.map_ofFn,Function.comp_def,realEq,complexEq,
    schedule,vmul,zmul,List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem replayEq (a b : ℕ) {x : Fraction} (hx : 0 < x.den) (A : Interp.MatrixZ n) (v : Fin n → VecZ) :
    replay a b x A v = (Interp.evaluate n a b x A v,operations a b x A v) := by
  simp only [replay,accumulate,List.map_ofFn,Function.comp_def,componentSpec,realEq,
    operations,zmul,List.append_assoc,List.cons_append,List.nil_append,Interp.evaluate,Transfer.ratio,
    Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg hx.le]
  rfl
