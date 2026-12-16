import FastCellAxes
import FastCellRequest

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N x : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Axes
open Line Line.Fixed Level RegularCount
variable {C : ChartZ}

inductive Arg where
  | sample | mesh | bits | lenA | lenB | a | b | j | k | ox | oy

def addr : Arg → ℕ
  | .sample => 9
  | .mesh => 48
  | .bits => 50
  | .lenA => 88
  | .lenB => 89
  | .a => 90
  | .b => 91
  | .j => 92
  | .k => 93
  | .ox => 94
  | .oy => 95

def inputs (N x : ℕ) (C : ChartZ) : Arg → ℤ
  | .sample => x
  | .mesh => denominator N
  | .bits => precision N
  | .lenA => C.s.A
  | .lenB => C.s.B
  | .a => C.s.a
  | .b => C.s.b
  | .j => C.j
  | .k => C.k
  | .ox => C.o.1
  | .oy => C.o.2

theorem bounded (h : Bounds N x C) (i : Arg) :
    Width.Small (151*precision N) (inputs N x C i) := by
  have g := h.coords
  have hb := h.valid.size
  unfold Online.chartSize at hb
  cases i with
  | sample => exact g.index
  | mesh => exact g.den
  | bits => exact scalarNat ((Nat.le_of_succ_le g.prec).trans Nat.lt_two_pow_self.le)
  | lenA | lenB => simp only [inputs]; apply scalarNat; omega
  | a | b | j | k | ox | oy => simp only [inputs]; apply scalarFromAbs; omega

def chartFields (C : ChartZ) : List ℤ :=
  [(C.s.A:ℤ),C.s.B,C.s.a,C.s.b,C.j,C.k,C.o.1,C.o.2]

theorem load (hw : 0 < w) (hp : RequestRead.Parameters N x M)
    (h : Batch.results M 88 (chartFields C)) : Inputs addr (inputs N x C) 96 M := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩ := h
  intro i
  cases i <;> simp only [addr,inputs,stored hw h0,stored hw h1,stored hw h2,stored hw h3,
    stored hw h4,stored hw h5,stored hw h6,stored hw h7,Int.cast_natCast,hp.sample,hp.grid,
    hp.bits] <;> decide

def axis (b u d : Formula Arg) : PairTerm Arg :=
  let v := Formula.input Arg.sample
  let m := Formula.input Arg.mesh
  let p := Formula.input Arg.bits
  ((0-b)*(Formula.nat 2*p + Formula.nat 69)*m*d,(v*b-u*m)*Formula.nat 9*m*d)

def norm (v : PairTerm Arg) := v.1*v.1+v.2*v.2

def terms : List (Formula Arg) :=
  let o := axis (.input .ox) (.input .oy) 1
  let a := axis (.input .a) (.input .j) (.input .lenA)
  let b := axis (.input .b) (.input .k) (.input .lenB)
  [Formula.less (norm a) (norm b),o.1,o.2,a.1,a.2,b.1,b.2]

def values (N x : ℕ) (C : ChartZ) : List ℤ :=
  let o := origin N x C
  let a := first N x C
  let b := second N x C
  [if swap N x C then 1 else 0,o.1,o.2,a.1,a.2,b.1,b.2]

theorem evaluated (N x : ℕ) (C : ChartZ) :
    terms.map (Formula.eval (inputs N x C)) = values N x C := by
  have hm : (denominator N:ℤ) = Short.modulus N := by simp [denominator,Short.modulus]
  simp [terms,axis,norm,inputs,values,swap,first,second,origin,Box.axisA,Box.axis,Box.sq,
    transposeZ,precision,hm,pow_two]

theorem valid (N x : ℕ) (C : ChartZ) : Batch.valid (inputs N x C) terms := by
  simp [Batch.valid,terms,axis,norm]

def run := Batch.fragment addr 96 terms
def base := Batch.scale 151 terms + 3

theorem machine (g : Size N w a c) (h : Ready m N s M)
    (hp : RequestRead.Parameters N x M) (hr : Batch.results M 88 (chartFields C))
    (hb : Bounds N x C) (hc : base ≤ c) :
    run.Works a c m N s M (fun T ↦
      Batch.results T 96 (values N x C) ∧ Stable M T 96 (Batch.depth terms)) := by
  rw [← evaluated]
  exact Batch.works _ g h (load g.positiveWidth hp hr) (valid N x C)
    (bounded hb) (by decide) (by decide) hc

theorem select (hw : 0 < w) (h : Batch.results M 96 (values N x C)) (u v : Level.Header) :
    (if (M 96).val = 0 then u else v) = pick N x C u v := by
  have he : decode (M 96) = if swap N x C then 1 else 0 := h.1
  rw [stored hw he,pick]
  by_cases hs : swap N x C
  · simp [hs,hw.ne']
  · simp [hs]

end Cells.Axes
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
