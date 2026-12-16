import FastTapeGenRounded
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

variable {p q : Family n} {d : Row n → ℕ}
def xy (p q : Family n) (x : Row n) : PairZ := ((p x).code,(q x).code)
def scanAt (p q : Family n) (d : Row n → ℕ) (x : Row n) :=
  nonneg n (Width.probe (d x) (Width.sizeArg n x.N (xy p q x)) x.b)
def roundAt (p q : Family n) (d : Row n → ℕ) (imaginary : Bool) (x : Row n) :=
  let v := xy p q x
  let u := if imaginary then sub (num 0) v.2 else v.1
  nonneg n (Width.cmp (mul u (num (d x*2^x.b))) (mag v) x.z)

theorem PairReady.checks (hn : 0 < n) (h : PairReady p q d) :
    Decides (row n) (scanAt p q d) ∧ ∀ i, Decides (row n) (roundAt p q d i) := by
  have hs := h.scale.decides hn (fun x => by have := lo x; omega)
  have hr := h.both.1.decides hn (fun x => by have := lo x; omega)
  have hi := h.both.2.decides hn (fun x => by have := lo x; omega)
  constructor
  · simpa only [scanAt,Width.probe,Width.sizeArg,bySize,xy,normF,mag,sq,
      diff,plus,times,flip,lit,joinForm,sub] using! hs
  · intro i
    cases i
    · simpa only [roundAt,Width.cmp,rounded,xy,normF,mag,sq,integer,intCode,
        diff,plus,times,flip,lit,joinForm,sub,Bool.false_eq_true,ite_false] using! hr
    · simpa only [roundAt,Width.cmp,rounded,xy,normF,mag,sq,integer,intCode,
        diff,plus,times,flip,lit,joinForm,sub,ite_true] using! hi

def keepAt (x : Row n) :=
  keep n (denom x.N) (coord n x.N x.a x.i x.j x.k x.t)

theorem cutReady (hn : n = Nodal.orders) : Decides (row n) keepAt := by
  obtain ⟨r,i⟩ := coordsReady hn
  have hp := r.mul r
  have hq := i.mul i
  have ht := litReady (const (row n) 16) (v:=fun _ => 4) (fun _ => by exact (show Tensor.Cap 16 4 by unfold Tensor.Cap; decide))
  have hd := litReady ((denCalc n).pow 2) (v:=fun x => 2*S x) (fun x => by
    have := lo x
    change Tensor.Cap (denom x.N ^ 2) (2*S x)
    rw [pow_two]
    exact ((Width.denomCap x.N).times (Width.denomCap x.N)).enlarge (by omega))
  have hr := ((ht.mul (hp.plus hq)).sub hd).decides
    (show 0 < n from hn.symm ▸ Fixed.sizePos) (fun x => by have := lo x; omega)
  simpa only [keepAt,keep,leCode,coord,re,im,realF,imagF,cosF,sinF,integer,
    intCode,cosine,sine,mag,sq,diff,plus,times,flip,lit,rot,unit,joinForm,sub] using! hr

inductive Test where
  | cutoff
  | size (squared : Bool)
  | round (squared imaginary : Bool)
  deriving DecidableEq

def operand (sq : Bool) (x : Row n) :=
  let v := coord n x.N x.a x.i x.j x.k x.t
  if sq then square v else v
def divisor (sq : Bool) (x : Row n) :=
  if sq then denom x.N ^ 2 else denom x.N

def expected (test : Test) (x : Row n) : Bool :=
  match test with
  | .cutoff => keepAt x
  | .size sq => nonneg n (Width.probe (divisor sq x) (Width.sizeArg n x.N (operand sq x)) x.b)
  | .round sq im =>
    let v := operand sq x
    let u := if im then sub (num 0) v.2 else v.1
    nonneg n (Width.cmp (mul u (num (divisor sq x*2^x.b))) (mag v) x.z)

open Nodal (orders)
theorem suite (hn : n = orders) (q : Test) : Decides (row n) (expected q) := by
  obtain ⟨h0,h1⟩ := inputsReady hn
  have hn' : 0 < n := hn.symm ▸ Fixed.sizePos
  obtain ⟨s0,r0⟩ := h0.checks hn'
  obtain ⟨s1,r1⟩ := h1.checks hn'
  have e0 : xy (re n) (im n) = operand false := by
    funext x
    simp only [xy,operand,coord,re,im,realF,imagF,cosF,sinF,integer,
      intCode,cosine,sine,diff,plus,times,flip,lit,rot,unit,joinForm,sub,Bool.false_eq_true,ite_false]
  have e1 : xy (sqRe (re n) (im n)) (sqIm (re n) (im n)) = operand true := by
    funext x
    simp only [xy,sqRe,sqIm,operand,coord,re,im,realF,imagF,cosF,sinF,integer,
      intCode,cosine,sine,diff,plus,times,flip,lit,rot,unit,joinForm,sub,square,sq,ite_true]
  cases q with
  | cutoff => exact cutReady hn
  | size sq =>
    cases sq
    · unfold scanAt at s0
      simp only [e0] at s0
      exact s0
    · unfold scanAt at s1
      simp only [e1] at s1
      exact s1
  | round sq im =>
    cases sq
    · have h := r0 im
      unfold roundAt at h
      simp only [e0] at h
      exact h
    · have h := r1 im
      unfold roundAt at h
      simp only [e1] at h
      exact h

