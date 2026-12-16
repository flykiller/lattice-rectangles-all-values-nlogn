import FastTapeProgram
import FastTapeLayout
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

-- Use the separation precision unconditionally. Biased x >= biased (-1).
def decision : Block :=
  .one 3 ▷ .op .sub 0 0 0 ▷ .op .sub 0 0 3 ▷ .op .shr 0 0 3 ▷
  .op .add 0 0 3 ▷ .op .add 4 4 0 ▷ .op .sub 0 0 3 ▷ .op .sub 0 0 3 ▷ .op .lt 5 0 4

theorem decideSpec {x : ℤ} (s : Bank w) (M : Mem w) (hw : 1800 ≤ w)
    (hx : Width.Small R x) (hr : R+1 < w) (h : s 4 = (x:Word w)) :
    ∃ t, Run (.cpu decision) s M t M ∧ (t 5).val ≤ 1 ∧ ((t 5).val = 1 ↔ -1 ≤ x) := by
  let a := set s 3 (wrap w 1)
  let b := gate a .sub 0 0 0
  let c := gate b .sub 0 0 3
  let d := gate c .shr 0 0 3
  let e := gate d .add 0 0 3
  let f := gate e .add 4 4 0
  let g := gate f .sub 0 0 3
  let j := gate g .sub 0 0 3
  let t := gate j .lt 5 0 4
  have ht := quotaLo hw
  refine ⟨t,.cpu (((Does.one s 3).bound.seq ((Does.op a .sub 0 0 0).bound.seq
    ((Does.op b .sub 0 0 3).bound.seq ((Does.op c .shr 0 0 3).bound.seq
    ((Does.op d .add 0 0 3).bound.seq ((Does.op e .add 4 4 0).bound.seq
    ((Does.op f .sub 0 0 3).bound.seq ((Does.op g .sub 0 0 3).bound.seq
      (Does.op j .lt 5 0 4).bound)))))))).up (by omega)),?_⟩
  have he : e 0 = high w := by
    change alu .add (alu .shr (alu .sub (alu .sub (s 0) (s 0)) (wrap w 1)) (wrap w 1)) (wrap w 1) = _
    rw [show alu .sub (s 0) (s 0) = 0 from Fin.ext (subSelf _),wrapEq,Nat.cast_one]
    rfl
  have hj : j 0 = alu .add ((-2:ℤ):Word w) (high w) := by
    change alu .sub (alu .sub (e 0) (wrap w 1)) (wrap w 1) = _
    rw [he,wrapEq,Nat.cast_one,subEq,subEq,addEq,Int.cast_neg,Int.cast_ofNat]; ring
  have hf : j 4 = alu .add (x:Word w) (high w) := by
    change alu .add (s 4) (e 0) = _
    rw [h,he]
  have h2 := decoded (show Width.Small 1 (-2) by unfold Width.Small; norm_num) (by omega : 1+1 < w)
  have h3 := decoded hx hr
  unfold decode at h2 h3
  constructor
  · change (alu .lt (j 0) (j 4)).val ≤ 1
    rw [Width.ltVal (by omega)]
    split <;> decide
  change (alu .lt (j 0) (j 4)).val = 1 ↔ _
  rw [Width.ltWord (by omega),hj,hf]
  omega

theorem refined {u : Code} {x : ℝ} (hn : 0 < n) (h : CyclicRow.Exact n u x) :
    -1 ≤ (u.eval (depth n u+2)).1 ↔ 0 ≤ x := by
  have hs := abs_le.mp (scaled h (depth n u+2))
  rw [pow_add] at hs
  constructor
  · intro hm
    have hm' : (-1:ℝ) ≤ (u.eval (depth n u+2)).1 := by exact_mod_cast hm
    by_contra! hx
    have hg := separated hn h (by exact_mod_cast hx.ne)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg hx] at hg
    linarith only [hs.2,hg,hm']
  · intro hx
    have hh : (-1:ℝ) ≤ (u.eval (depth n u+2)).1 := by
      linarith only [hs.1,show 0 ≤ x*2^depth n u by positivity]
    exact_mod_cast hh

variable {p : Form} {e d : ℕ} {x : ℝ}

def test (p : Form) (d a : ℕ) := p.body d a ⋄ .cpu decision
def args (p : Form) (n : ℕ) := p.args (depth n p.code+2)

theorem signSpec (hp : Verified p e) (h : CyclicRow.Exact n p.code x) (hn : 0 < n)
    (hr : (e+1)*(4*n)+e+3 ≤ R) (hw : 22*R+1800 ≤ w)
    (hd : p.level ≤ d) (ha : d < a) (s : Bank w) (M : Mem w) (hM : Loaded M a (args p n)) :
    ∃ t L, Run (test p d a) s M t L ∧ Keeps M L d ∧ ((t 5).val = (nonneg n p.code).toNat) := by
  have hh : depth n p.code+2+e ≤ R := by
    have hg : depth n p.code ≤ (e+1)*(4*n) := Nat.mul_le_mul_right _ hp.budget.log
    omega
  obtain ⟨u,L,hu,hl,hv⟩ := hp.works hh hw hd ha s M hM
  have hx := (Width.vector (hp.budget.run hh).out.2.2 le_rfl).1
  obtain ⟨t,ht,hb,he⟩ := decideSpec u L (by omega) hx (by omega) hv.1
  refine ⟨t,L,hu.seq ht,hl,?_⟩
  rw [refined hn h,← nonnegEq hn h] at he
  cases hval : nonneg n p.code with
  | false =>
    rw [hval] at he
    have hh' : (t 5).val ≠ 1 := fun hv => Bool.false_ne_true (he.mp hv)
    change (t 5).val = (0:ℕ)
    omega
  | true =>
    exact he.mpr hval

