import FastEvalJob
import FastEvalRound
namespace Rectangles.Analysis.Digits.Fast.NodeEval
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k : ℕ} {w p : Bool}


open Direct
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

def plusQ (x y : Fraction) := (Ball.plus ⟨x,0⟩ ⟨y,0⟩).out

theorem plusQEq (x y : Fraction) :
    Series.val (plusQ x y) = Series.val x + Series.val y :=
  Ball.plusEq ⟨x,0⟩ ⟨y,0⟩

def computeQ (n q : ℕ) (h : Fin n → Fin orders) (N t s m c b e g f : ℕ)
    (w p : Bool) (T : Rows) (u : Fin n → VecZ) (v : Payload) : Fraction :=
  let x := jobQ n h N s m b c e w p T u (pickJob N t s m v)
  match v with
    | .whole l j z => plusQ x (leafQ n N s m l j f p z)
    | .focused _ (.flat _) => x
    | .focused _ (.box C a _) => plusQ (blockQ n q N s m c e g w p C a u) x

theorem computeError (hn : 2 ≤ N) (hm : 0 < m) (t s c : ℕ) (w p : Bool) (v : Payload)
    (hv : fits N t s m v) :
    ‖Series.val (computeQ orders Build.Q id N t s m c (Words.rowBits N)
      (Regular.sampleBits N) (Words.boxBits N) (keepBits N) w p
      (rows orders N) (Regular.samples N w) v) -
      Direct.interpret N t ((s:ℝ)/m) w p v‖ ≤ 26*stepSize c := by
  have he := jobError hn hm s c w p _ hv.1
  have hc := small c
  have hu : 25*stepSize c ≤ 26*stepSize c := by linarith
  cases v with
  | whole l j z =>
    rw [computeQ,plusQEq,leafQEq _ _ _ _ hm,wholePart _ _ _ _ _ hm,add_sub_add_right_eq_sub]
    exact he.trans hu
  | focused k v =>
    obtain ⟨hk,ht⟩ := hv.2
    cases v with
    | flat z =>
      simp only [computeQ,Direct.interpret,packetValue,pickJob] at he ⊢
      rw [inCellEq hk ht] at he
      exact he.trans hu
    | box C a z =>
      rw [computeQ,plusQEq,Direct.interpret,packetValue]
      rw [pickJob,← mainPart,atPoint N s hm] at he
      exact (Level.sumPair (blockError N s c hm w p C a) he).trans (by linarith)

