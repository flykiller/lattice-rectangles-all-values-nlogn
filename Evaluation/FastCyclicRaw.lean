import FastPoleArithmetic
import FastFractionBounds
import FastCyclicEntry
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Width
open Line Line.Fixed Line.ZTransform
open Tensor (Cap capOne capTwo capFour)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N n i j a b k t d w B e f r m : ℕ} {u v : Code}

variable {x y : ℤ} {s z : VecZ}

theorem Small.div (hx : Small e x) (hy : 0 < y) : Small e (x/y) := by
  have ha := abs_le.mp hx
  have hp : (0:ℤ) ≤ 2^e := by positivity
  have hm := mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) hp
  rw [mul_one] at hm
  rw [Small,abs_le]
  constructor
  · rw [Int.le_ediv_iff_mul_le hy,neg_mul]
    omega
  · rw [← Int.lt_add_one_iff,Int.ediv_lt_iff_lt_mul hy,add_mul,one_mul]
    omega

structure RoundRaw (w : ℕ) (x y : ℤ) : Prop where
  positive : 0 < y
  scaled : Small w (2*x)
  num : Small w (2*x+y)
  den : Small w (2*y)
  output : Small w (Fixed.nearest x y)

theorem rounding (hx : Small e x) (hy : Small e y) (hp : 0 < y) (hw : e+2 ≤ w) :
    RoundRaw w x y := by
  have ha := (powSmall 1).prod hx
  have hb : Small w (2*x+y) := ((ha.sum (hy.up (by omega))).up (by omega))
  exact ⟨hp,ha.up (by omega),hb,((powSmall 1).prod hy).up (by omega),hb.div (by omega)⟩

theorem vector (h : fits e s) (hw : e ≤ w) : VectorFits w s :=
  ⟨Small.up (e:=e-1) h.1.le (by omega),Small.up (e:=e-1) h.2.le (by omega)⟩

structure Products (w : ℕ) (s z : VecZ) : Prop where
  rr : Small w (s.1*z.1)
  ii : Small w (s.2*z.2)
  ri : Small w (s.1*z.2)
  ir : Small w (s.2*z.1)
  result : VectorFits w (Fixed.times s z)

theorem products (hs : VectorFits e s) (hz : VectorFits f z) (hw : e+f+1 ≤ w) :
    Products w s z := by
  have ha := hs.1.prod hz.1
  have hb := hs.2.prod hz.2
  have hc := hs.1.prod hz.2
  have hd := hs.2.prod hz.1
  exact ⟨ha.up (by omega),hb.up (by omega),hc.up (by omega),hd.up (by omega),
    (ha.diff hb).up hw,(hc.sum hd).up hw⟩

def ShrinkFits (w : ℕ) (s : VecZ) (b : ℕ) :=
  RoundRaw w s.1 (2^b) ∧ RoundRaw w s.2 (2^b)
theorem shrinkFits (h : VectorFits e s) (hb : b ≤ e) (hw : e+2 ≤ w) :
    ShrinkFits w s b :=
  ⟨rounding h.1 ((powSmall b).up hb) (by positivity) hw,
   rounding h.2 ((powSmall b).up hb) (by positivity) hw⟩

theorem Trace.out (h : Trace w B u) : Out w B u := by cases h <;> assumption

theorem productStep (hu : Trace w B u) (hv : Trace w B v) (hb : b ≤ 2*w) :
    Products (2*w+7) (u.eval B) (v.eval B) ∧
    ShrinkFits (2*w+9) (Fixed.times (u.eval B) (v.eval B)) b := by
  have h := products (vector hu.out.2.2 le_rfl) (vector hv.out.2.2 le_rfl)
    (w:=2*w+7) (by omega)
  exact ⟨h,shrinkFits h.result (by omega) (by omega)⟩

theorem sumStep (hu : Trace w B u) (hv : Trace w B v) :
    ShrinkFits (w+6) (u.eval B + v.eval B) 3 := by
  have ha := vector hu.out.2.2 le_rfl
  have hb := vector hv.out.2.2 le_rfl
  exact shrinkFits (e:=w+3+1) ⟨ha.1.sum hb.1,ha.2.sum hb.2⟩ (by omega) (by omega)

theorem PhaseFits.raw (h : PhaseFits w B n i) (hj : j ≤ Seeds.steps B) :
    let s := Seeds.iterate (2^(2*Seeds.steps B))
      (Seeds.start B (Seeds.common B) true (2*↑(i%n)) n) j
    Products (12*w+1100) s s ∧ ShrinkFits (12*w+1102) (Fixed.times s s) (2*Seeds.steps B) ∧
      ShrinkFits (12*w+1102) s (2*Seeds.steps B-B) := by
  have hh := h.input
  have hv := vector (h.chain j hj) le_rfl
  have hp := products hv hv (w:=12*w+1100) (by unfold Seeds.steps; omega)
  exact ⟨hp,shrinkFits hp.result (by unfold Seeds.steps; omega) (by omega),
    shrinkFits hv (by omega) (by unfold Seeds.steps; omega)⟩

