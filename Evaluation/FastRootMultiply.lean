import FastRamResult
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

def fromMem (r : Reg) : Block := .input 0 ▷ .op .bor 1 r r ▷ multiply
def fromY (r : Reg) : Block := .op .bor 0 5 5 ▷ .op .bor 1 r r ▷ multiply

theorem memMul (hw : 0 < w) (z : Word w) (s : Bank w) (r : Reg) (hr : r = 6 ∨ r = 7) :
    ∃ t, Bound z (fromMem r) s t (10*w+5) ∧ Kept s t ∧ t 2 = z * s r := by
  let a := set (gate s .sub 0 0 0) 0 z
  let b := gate a .bor 1 r r
  obtain ⟨t,hb,ht,he⟩ := multiplySpec hw z b
  refine ⟨t,((Does.input s 0).bound.seq ((Does.op a .bor 1 r r).bound.seq hb)).up (by omega),
    (show Kept s b from ⟨rfl,rfl,rfl,rfl⟩).trans ht,?_⟩
  change t 2 = z * alu .bor (a r) (a r) at he
  rw [copyEq] at he
  rcases hr with rfl|rfl <;> exact he

theorem yMul (hw : 0 < w) (z : Word w) (s : Bank w) (r : Reg) (hr : r = 6 ∨ r = 7) :
    ∃ t, Bound z (fromY r) s t (10*w+4) ∧ Kept s t ∧ t 2 = s 5 * s r := by
  let a := gate s .bor 0 5 5
  let b := gate a .bor 1 r r
  obtain ⟨t,hb,ht,he⟩ := multiplySpec hw z b
  refine ⟨t,((Does.op s .bor 0 5 5).bound.seq ((Does.op a .bor 1 r r).bound.seq hb)).up (by omega),
    (show Kept s b from ⟨rfl,rfl,rfl,rfl⟩).trans ht,?_⟩
  change t 2 = alu .bor (s 5) (s 5) * alu .bor (a r) (a r) at he
  rw [copyEq,copyEq] at he
  rcases hr with rfl|rfl <;> exact he

def complexBlock : Block :=
  fromMem 6 ▷ .op .bor 4 2 2 ▷ fromY 7 ▷ .op .sub 4 4 2 ▷
  fromY 6 ▷ .op .bor 5 2 2 ▷ fromMem 7 ▷ .op .add 5 5 2

theorem complexMul (hw : 0 < w) (z : Word w) (s : Bank w) {u v : VecZ}
    (hx : z = (u.1:Word w)) (hy : s 5 = (u.2:Word w))
    (hr : s 6 = (v.1:Word w)) (hi : s 7 = (v.2:Word w)) :
    ∃ t, Bound z complexBlock s t (40*w+22) ∧ Holds t (Fixed.times u v) := by
  obtain ⟨a,ha,ka,ea⟩ := memMul hw z s 6 (.inl rfl)
  let b := gate a .bor 4 2 2
  obtain ⟨c,hc,kc,ec⟩ := yMul hw z b 7 (.inr rfl)
  let d := gate c .sub 4 4 2
  obtain ⟨e,he,ke,ee⟩ := yMul hw z d 6 (.inl rfl)
  let f := gate e .bor 5 2 2
  obtain ⟨g,hg,kg,eg⟩ := memMul hw z f 7 (.inr rfl)
  let t := gate g .add 5 5 2
  refine ⟨t,?_,?_⟩
  · exact (ha.seq ((Does.op a .bor 4 2 2).bound.seq (hc.seq
      ((Does.op c .sub 4 4 2).bound.seq (he.seq ((Does.op e .bor 5 2 2).bound.seq
        (hg.seq (Does.op g .add 5 5 2).bound))))))).up (by omega)
  · have hb : b 4 = z*s 6 := (copyEq _).trans ea
    have hc4 := kc.1.trans hb
    have hc5 : d 5 = (u.2:Word w) := kc.2.1.trans (ka.2.1.trans hy)
    have hc6 : d 6 = (v.1:Word w) := kc.2.2.1.trans (ka.2.2.1.trans hr)
    have hf7 : f 7 = (v.2:Word w) := ke.2.2.2.trans (kc.2.2.2.trans (ka.2.2.2.trans hi))
    have hg5 : g 5 = d 5*d 6 := kg.2.1.trans ((copyEq _).trans ee)
    have hg4 : t 4 = alu .sub (c 4) (c 2) := kg.1.trans ke.1
    change c 2 = a 5 * a 7 at ec
    constructor
    · change t 4 = Int.cast (u.1*v.1-u.2*v.2)
      rw [hg4,subEq,hc4,ec,ka.2.1,ka.2.2.2,hx,hy,hr,hi,Int.cast_sub,Int.cast_mul,Int.cast_mul]
    · change alu .add (g 5) (g 2) = Int.cast (u.1*v.2+u.2*v.1)
      rw [addEq,hg5,hc5,hc6,eg,hf7,hx,Int.cast_add,Int.cast_mul,Int.cast_mul,add_comm]
