import FastCellPlane

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N x : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.PlaneRead
open Line Line.Fixed Level
variable {C : ChartZ} {u v : Level.Header}

def span : Formula Arg :=
  let p := Formula.nat 64
  p*p*(p*p)+1

theorem spanEval (V : Arg → ℤ) : Formula.eval V span = (4096*4096+1:ℤ) := by
  simp only [span,Formula.evalPlus,Formula.evalTimes,Formula.evalOne,Formula.evalNat]
  decide

def terms : List (Formula Arg) :=
  let rad := Formula.input Arg.radius
  let p := Formula.input Arg.bits
  let fine := Formula.input Arg.fine
  let t := Formula.input Arg.flag
  let d := choose t (.input .lenB) (.input .lenA)
  let a := choose t (.input .vx) (.input .ux)
  let b := choose t (.input .vy) (.input .uy)
  let m := (Formula.nat 64*Formula.nat 64*Formula.nat 32+1)*(rad*rad)*fine
  let n := span*(p+1)*fine
  [Formula.clamp (.input .ax+m),Formula.clamp (.input .ay+n),
    Formula.clamp (.input .bx+m),Formula.clamp (.input .byCoord+n),
    Formula.clamp (a-1),Formula.clamp (b+(d+1))]

def horizontal (N : ℕ) (u : ℤ) :=
  (u+((4096*32+1)*Short.radius N^2*fineZ N:ℕ)).toNat

def vertical (N : ℕ) (u : ℤ) :=
  (u+((4096*4096+1)*(precision N+1)*fineZ N:ℕ)).toNat

def values (N : ℕ) (C : ChartZ) (h : Level.Header) (z : Build.Key) : List ℤ :=
  let q := h.address.code
  [(horizontal N z.1.1:ℤ),vertical N z.1.2,horizontal N z.2.1,vertical N z.2.2,
    ((q.1.1-1).toNat:ℤ),((q.1.2+((C.s.A+1:ℕ):ℤ)).toNat:ℤ)]

def output (N x : ℕ) (C : ChartZ) (u v : Level.Header) :=
  values N (Axes.oriented N x C) (Axes.pick N x C u v) (Rounded.key N x C)

theorem evaluated (N x : ℕ) (C : ChartZ) (u v : Level.Header) :
    terms.map (Formula.eval (inputs N x C u v)) = output N x C u v := by
  rw [output,Axes.orientEq,Axes.pick]
  by_cases h : Axes.swap N x C <;>
    simp [terms,choose,spanEval,Formula.evalPlus,Formula.evalTimes,Formula.evalNat,Formula.evalOne,inputs,h,values,horizontal,vertical,transposeZ,pow_two]

theorem valid (N x : ℕ) (C : ChartZ) (u v : Level.Header) :
    Batch.valid (inputs N x C u v) terms := by
  simp [Batch.valid,terms,choose,span]

def run := Batch.fragment addr 114 terms
def base := Batch.scale 2268 terms + 3

theorem machine (g : Size N w a c) (h : Ready m N s M)
    (p : Parameters N x C u v M) (h96 : Batch.results M 96 (Axes.values N x C))
    (hk : Batch.results M 110 (Rounded.values (Rounded.key N x C)))
    (hb : Axes.Bounds N x C) (hu : OrderRead.valid N u) (hv : OrderRead.valid N v)
    (hc : base ≤ c) :
    run.Works a c m N s M (fun T ↦
      Batch.results T 114 (output N x C u v) ∧ Stable M T 114 (Batch.depth terms)) := by
  rw [← evaluated]
  exact Batch.works _ g h (load g.positiveWidth p h96 hk) (valid N x C u v)
    (bounded hb hu hv) (by decide) (by decide) hc

end Cells.PlaneRead
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
