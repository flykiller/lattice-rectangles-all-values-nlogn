import FastEvalRational
namespace Rectangles.Analysis.Digits.Fast.NodeEval
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k : ℕ} {w p : Bool}


attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

def packetSize (n : ℕ) (h : Fin n → Fin orders) (N m d : ℕ) (p : Bool)
    (r : Row) (v : Series.Packet) : ℕ :=
  let x := (Interp.weight N p (Line.index r v.key.atTerm)).cap
  let y := (Interp.slopeZ N p r).cap
  let f := fun z : Words.Vector => Interp.charge n (fun i => z (h i))
  let t := fun z : Series.Tail => 3*x*f z.plain + 3*y*f z.weighted
  let scale := 3*((Center.size N m * 1)^d+1)*1
  3*scale*t v.left + (Series.vector v.term).bound + 3*scale*t v.right

theorem packetSizeEq (n : ℕ) (h : Fin n → Fin orders) (N s m d a b c : ℕ) (p : Bool)
    (u : Interp.Bank n) (r : Row) (v : Series.Packet) :
    (packetQ n h N s m d a b c p u r v).cap = packetSize n h N m d p r v := rfl

def expense (n : ℕ) (h : Fin n → Fin orders) (N s m : ℕ)
    (w p : Bool) (r : Row) (v : RowData) (u : Fin n → VecZ) :=
  (if w then packetSize n h N m 2 p r v.second else packetSize n h N m 1 p r v.first) +
    polyLimit n N s m (Interp.mass n u) p r v.powers

def combined (n : ℕ) (h : Fin n → Fin orders) (N s m a b c e : ℕ)
    (w p : Bool) (r : Row) (v : RowData) (u : Fin n → VecZ) :=
  let pole := if w then packetQ n h N s m 2 a b c p (Interp.prepare n N a) r v.second
    else (packetQ n h N s m 1 a b c p (Interp.prepare n N a) r v.first).neg
  pole.plus (polyQ n N s m a p r v.powers (Regular.build n N a e u))

theorem combinedCap (n : ℕ) (h : Fin n → Fin orders) (N s m a b c e : ℕ)
    (w p : Bool) (r : Row) (v : RowData) (u : Fin n → VecZ) :
    (combined n h N s m a b c e w p r v u).cap =
    expense n h N s m w p r v u := by
  cases w <;> simp only [combined,Ball.plus,Ball.neg,polyCap,packetSizeEq,expense,
    Bool.false_eq_true,ite_false,ite_true]

theorem combinedValid (N s a c : ℕ) (hm : 0 < m) (w p : Bool) (r : Row) (v : RowData) :
    Ball.Valid a (combined orders id N s m a (Words.rowBits N) c (Regular.sampleBits N)
      w p r v (Regular.samples N w)) (rowResult N ((s:ℝ)/m) r w p c v) := by
  unfold rowResult
  cases w
  · simp only [combined,Regular.atZero,Regular.geomDeriv,Bool.false_eq_true,ite_false,
      zero_mul,zero_add,neg_one_mul]
    exact (packetQValid N s a c hm p r (d:=1) (Or.inl rfl) v.first).neg.plus
      (polyQValid N s a hm false p r v.powers)
  · simp only [combined,Regular.atZero,Regular.oddDeriv,ite_true,one_mul,zero_mul,add_zero]
    exact (packetQValid N s a c hm p r (d:=2) (Or.inr rfl) v.second).plus
      (polyQValid N s a hm true p r v.powers)

def rowQ (n : ℕ) (h : Fin n → Fin orders) (N s m b c e : ℕ) (w p : Bool)
    (r : Row) (v : RowData) (u : Fin n → VecZ) : Fraction :=
  let f := fun a => combined n h N s m a b c e w p r v u
  (f (c+extra (expense n h N s m w p r v u))).out

theorem rowQError (N s c : ℕ) (hm : 0 < m) (w p : Bool) (r : Row) (v : RowData) :
    ‖Series.val (rowQ orders id N s m (Words.rowBits N) c (Regular.sampleBits N)
      w p r v (Regular.samples N w)) - rowResult N ((s:ℝ)/m) r w p c v‖ ≤ stepSize c/4 := by
  let M := expense orders id N s m w p r v (Regular.samples N w)
  have he := (combinedValid N s (c+extra M) c hm w p r v).error
  rw [combinedCap] at he
  exact he.trans (extraStep c M)

structure Rows where
  first : Series.Tables
  second : Series.Tables
  powers : Powers

def rows (n N : ℕ) : Rows :=
  ⟨CyclicRow.build N 1,CyclicRow.build N 2,makePowers N n⟩

def rowData (n N s m c : ℕ) (p : Bool) (r : Row) (T : Rows) :=
  (getRow N s m r p n ⟨T.first,T.second,T.powers,Center.init N m c⟩).data

theorem dataEq (N s m c : ℕ) (p : Bool) (r : Row) :
    rowData orders N s m c p r (rows orders N) =
      (getRow N s m r p orders (standardRows N m c)).data := by
  rw [rowData,rows,CyclicRow.buildEq N (d:=1) (Or.inl rfl),CyclicRow.buildEq N (d:=2) (Or.inr rfl)]
  rfl

