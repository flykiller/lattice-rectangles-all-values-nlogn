import FastCellOriented

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N x : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Rounded
open Line Line.Fixed Level
variable {C : ChartZ}

def quantities (u : PairTerm Arg) :=
  snapTerms (Formula.input Arg.factor) u divisor

def terms : List (Formula Arg) :=
  let v := quantities oTerm
  let z := quantities other
  [v.1,v.2,z.1,z.2]

def values (z : Build.Key) := [z.1.1,z.1.2,z.2.1,z.2.2]

theorem evaluated (h : Axes.Bounds N x C) :
    terms.map (Formula.eval (inputs N x C)) = values (key N x C) := by
  have hd : Formula.eval (inputs N x C) (.input .factor) = 2^Box.bits N := rfl
  change values (pairEval (inputs N x C) (quantities oTerm),
    pairEval (inputs N x C) (quantities other)) = _
  rw [quantities,quantities,snapEval hd (nonzero h),snapEval hd (nonzero h),
    originEq,divisorEq,otherEq]
  rfl

theorem valid (h : Axes.Bounds N x C) : Batch.valid (inputs N x C) terms := by
  have hd : Formula.valid (inputs N x C) (.input .factor) := True.intro
  have ho : pairValid (inputs N x C) oTerm := ⟨True.intro,True.intro⟩
  have ha := snapValid hd ho (divisorValid N x C) (nonzero h)
  have hb := snapValid hd (otherValid N x C) (divisorValid N x C) (nonzero h)
  exact ⟨ha.1,ha.2,hb.1,hb.2,True.intro⟩

def run := Batch.fragment addr 110 terms
def base := Batch.scale 755 terms + 3

theorem machine (g : Size N w a c) (h : Ready m N s M)
    (ht : Batch.results M 96 (Axes.values N x C)) (hf : M 86 = (2:Word w)^Box.bits N)
    (hb : Axes.Bounds N x C) (hc : base ≤ c) :
    run.Works a c m N s M (fun T ↦
      Batch.results T 110 (values (key N x C)) ∧ Stable M T 110 (Batch.depth terms)) := by
  rw [← evaluated hb]
  exact Batch.works _ g h (load g.positiveWidth ht hf) (valid hb) (bounded hb)
    (by decide) (by decide) hc

def received (T : Mem w) : Build.Key :=
  ((decode (T 110),decode (T 111)),(decode (T 112),decode (T 113)))

theorem read (h : Batch.results M 110 (values (key N x C))) :
    received M = Box.key N x (denominator N) (Axes.oriented N x C) := by
  obtain ⟨h0,h1,h2,h3,_⟩ := h
  rw [received,h0,h1,h2,h3]
  rfl

end Cells.Rounded
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
