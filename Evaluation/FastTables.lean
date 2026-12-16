import FastMixed
namespace Rectangles.Analysis.Digits.Fast.Machine.Mixed
open Poles Tensor
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {e : ℕ}

-- Nonunits get the one-past-end sentinel. Only units are used as convolution inputs.
structure Tables (e : ℕ) where
  dims : List ℕ
  forward : Array ℕ
  backward : Array (U e)

def build (r : Radices (U e)) : Tables e :=
  let f := Array.ofFn fun i : Fin e =>
    if h : i.val.Coprime e then (r.code (ZMod.unitOfCoprime i.val h)).val else r.shape.size
  let g := Array.ofFn r.code.symm
  ⟨r.dims,f,g⟩

def tables (he : 0 < e) := build (radix he)
def index (t : Tables e) (u : U e) := t.forward.getD (val u) t.backward.size
def read (t : Tables e) (i : ℕ) := t.backward.getD i 1

theorem indexEq (he : 0 < e) (r : Radices (U e)) (u : U e) :
    index (build r) u = (r.code u).val := by
  let : NeZero e := ⟨he.ne'⟩
  have h : ZMod.unitOfCoprime (val u) (valCoprime u) = u := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime]
    exact ZMod.natCast_zmod_val _
  simp only [index,build,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left (valBound he u),
    Option.getD_some,dite_eq_left (valCoprime u),h]

theorem readEq (r : Radices (U e)) (i : Fin r.shape.size) :
    read (build r) i.val = r.code.symm i := by
  simp only [read,build,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left i.isLt,
    Option.getD_some]

structure Correct (t : Tables e) : Prop where
  forwardSize : t.forward.size = e
  backwardSize : t.backward.size = e.totient
  capacity : t.dims.prod = t.backward.size
  back : ∀ u, val u < t.forward.size ∧ index t u < t.backward.size ∧ read t (index t u) = u
  forth : ∀ i < t.backward.size, val (read t i) < t.forward.size ∧ index t (read t i) = i
  sentinel : ∀ i < e, ¬i.Coprime e → t.forward.getD i 0 = t.backward.size

theorem tablesCorrect (he : 0 < e) : Correct (tables he) := by
  unfold tables
  generalize radix he = r
  have hf : (build r).forward.size = e := Array.size_ofFn
  have hg : (build r).backward.size = r.shape.size := Array.size_ofFn
  refine ⟨hf,hg.trans (sizeEq he r),(dimension r.shape).trans hg.symm,?_,?_,?_⟩
  · intro u
    rw [hf,hg,indexEq he,readEq,Equiv.symm_apply_apply]
    exact ⟨valBound he _,(r.code u).isLt,rfl⟩
  · intro i hi
    have hu : i < r.shape.size := hi.trans_eq hg
    have ha := readEq r ⟨i,hu⟩
    rw [hf,ha,indexEq he,Equiv.apply_symm_apply]
    exact ⟨valBound he _,rfl⟩
  · intro i hi hn
    simp only [build,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,
      Option.getD_some,dite_eq_right hn,Array.size_ofFn]

end Rectangles.Analysis.Digits.Fast.Machine.Mixed
