import FastPoleConvert
import FastInterpRequest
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

theorem samples {v : Words.Vector} (h : Cap (Interp.charge orders (v ∘ id)) L)
    (j : Fin orders) : VectorFits L (v j) := by
  apply fromMag
  have hh : Interp.mass orders (v ∘ id) ≤ 2^L :=
    (Nat.le_mul_of_pos_left _ Fixed.sizePos).trans h
  rw [Interp.mass,Fin.sum_ofFn] at hh
  exact le_trans (single_le_sum (f:=fun i => (Series.vector ((v ∘ id) i)).bound)
    (fun _ _ => Nat.zero_le _) (mem_univ j)) hh

def Col (N L a b : ℕ) (x : Fraction) (v : Words.Vector) :=
  Normal N (27*L) x ∧
  Trace orders (7*(27*L)) a b (Interp.normalized N x) (Interp.table orders (Interp.roots orders a)) v ∧
  Fr (colW orders L) (Interp.column orders id N a b (Interp.roots orders a) x v).out

theorem col {x : Fraction} {v : Words.Vector} (h : Data N L) (ha : a ≤ 61*L)
    (hx : Fr (27*L) x) (hv : Cap (Interp.charge orders (v ∘ id)) (4*L)) :
    Col N L a (Words.rowBits N) x v := by
  have hl := h.room
  have hb := h.row
  unfold Words.rowSigned at hb
  have hf := normalize (N:=N) (by have := h.prec; omega) (by omega) hx
  have he := evaluator Fixed.sizePos (h.orderCap.enlarge (by omega))
    (a:=a) (b:=Words.rowBits N) (by omega) (by omega) hf.2.2.2
    (A:=Interp.table orders (Interp.roots orders a)) (v:=v)
    (fun j i => widen (roots a j i) (by omega)) (fun j => widen (samples hv j) (by omega))
  refine ⟨hf,he,?_⟩
  have hc : Interp.canonical x = x := by
    rw [Interp.canonical,ite_eq_right hx.pos.ne',ite_eq_right (not_lt.mpr hx.pos.le)]
  simp only [Interp.column,Interp.applyZ,hc,id_eq]
  exact he.result

def Half (N L a : ℕ) (x : Fraction) (u v : Interp.Ball) (t : Series.Tail) :=
  Col N L a (Words.rowBits N) x t.plain ∧ Col N L a (Words.rowBits N) x t.weighted ∧
  Fr (halfW orders L) (Interp.half orders id N a (Words.rowBits N) (Interp.prepare orders N a) x u v t).out

theorem half {x : Fraction} {u v : Interp.Ball} (h : Data N L) (ha : a ≤ 61*L)
    (hx : Fr (27*L) x) (hu : Fr (4*L) u.out) (hv : Fr (4*L) v.out)
    (hd : d = 1 ∨ d = 2) (t : Series.Address) :
    Half N L a x u v (Series.readTail (CyclicRow.build N d) t) := by
  have hl := h.room
  have h1 := col h ha hx ((fetchCap orders id (CyclicRow.build N d).plain t).trans (stored h hd false))
  have h2 := col h ha hx ((fetchCap orders id (CyclicRow.build N d).weighted t).trans (stored h hd true))
  exact ⟨h1,h2,((hu.mul h1.2.2).add (hv.mul h2.2.2)).up (by unfold halfW; omega)⟩
