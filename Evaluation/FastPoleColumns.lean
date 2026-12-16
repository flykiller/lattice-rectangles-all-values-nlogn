import FastPoleInputs
import FastInterpNormalize

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
open TransferWidth (Fr)
open InterpWidth (colW)
variable {L N n a b : ℕ} {h : Fin n → Fin Nodal.orders}
  {x : Series.Fraction} {v : Series.Tail}

def tailValues (L : ℕ) (h : Fin n → Fin Nodal.orders) (v : Series.Tail) :=
  ∀ i, Bounded (4*L) (v.plain (h i)) ∧ Bounded (4*L) (v.weighted (h i))

theorem poleColumn (hn : 0 < n) (hl : 32 ≤ L) (hp : precision N ≤ L)
    (hc : n ≤ 2^L) (ha : a ≤ L) (hb : b ≤ L) (hx : Fr (27*L) x)
    {w : Words.Vector} (hw : ∀ i, Bounded (4*L) (w (h i))) :
    Fr (colW n L) (Interp.column n h N a b (Interp.roots n a) x w).out := by
  have hf := InterpWidth.normalize (N:=N) (by omega) (by omega) hx
  have hu (j i : Fin n) : CyclicRow.Width.VectorFits (7*(27*L))
      (Interp.table n (Interp.roots n a) j i) :=
    (rootsWidth n a ⟨(i.val*j.val)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩).up (by omega)
  have he := InterpWidth.evaluator hn (Tensor.Cap.enlarge (show Tensor.Cap n L from hc)
    (show L ≤ 7*(27*L) by omega)) (a:=a) (b:=b) (by omega) (by omega) hf.2.2.2 hu
      (v:=fun i => w (h i)) (fun i => (hw i).up (by omega))
  have hk : Interp.canonical x = x := by
    rw [Interp.canonical,ite_eq_right hx.pos.ne',ite_eq_right (not_lt.mpr hx.pos.le)]
  simp only [Interp.column,Interp.applyZ,hk]
  exact he.result

theorem poleTail (hn : 0 < n) (hl : 32 ≤ L) (hp : precision N ≤ L)
    (hc : n ≤ 2^L) (ha : a ≤ L) (hb : b ≤ L) (hx : Fr (27*L) x)
    (hv : tailValues L h v) : poleColumns L N a b h (Interp.prepare n N a) x v :=
  ⟨poleColumn hn hl hp hc ha hb hx (fun i => (hv i).1),
   poleColumn hn hl hp hc ha hb hx (fun i => (hv i).2)⟩

end Rectangles.Analysis.Digits.Fast.RegularCount
