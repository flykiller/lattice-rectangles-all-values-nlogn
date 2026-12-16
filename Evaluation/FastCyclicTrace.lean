import FastCyclicBudget
import FastTensorWidth
import SeedCost
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Width
open Line Line.Fixed Line.ZTransform
open Tensor (Cap capOne capTwo capFour)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N n i j a b k t d w B e f r m : ℕ} {u v : Code}

-- The certificate follows DigitCore.eval down to each phase, including
-- both nested guard precisions. It concerns a single call, not all Codes.
structure PhaseFits (w B n i : ℕ) : Prop where
  input : B ≤ w
  size : n ≤ 2^w
  work : Seeds.setupJobs B 1 ≤ 12*w+984
  angle : |Seeds.piNum (Seeds.steps B+10)*(2*↑(i%n))*2^Seeds.steps B| ≤
    (2:ℤ)^(4*Seeds.steps B+36+w)
  den : 2^(2*(Seeds.steps B+10))*n ≤ 2^(2*Seeds.steps B+20+w)
  chain : Seeds.boundedRun B true (2*↑(i%n)) n

theorem phaseFits (hn : 0 < n) (hw : n ≤ 2^w) (h : B ≤ w) (i : ℕ) :
    PhaseFits w B n i := by
  have hc : |2*((i%n:ℕ):ℤ)| ≤ 6*(n:ℤ) := by
    have := Nat.mod_lt i hn
    rw [abs_of_nonneg (by positivity)]
    omega
  have hz := Seeds.linearSize (k:=Seeds.steps B) hc hw
  exact ⟨h,hw,(Seeds.setupBound B (n:=1) (by decide)).trans (by omega),hz.1,hz.2,
    Seeds.runBound B hn hc (by simp [Seeds.argument])⟩

def Out (w B : ℕ) (u : Code) :=
  B ≤ w ∧ Cap u.bound w ∧ fits (w+3) (u.eval B)

inductive Trace (w : ℕ) : ℕ → Code → Prop
  | lit {B a : ℕ} : Out w B (num a) → Trace w B (num a)
  | unit {B : ℕ} : Out w B imag → Trace w B imag
  | root {B n i : ℕ} : Out w B (phase n i) → PhaseFits w B n i → Trace w B (phase n i)
  | opposite {B : ℕ} {u : Code} : Out w B (neg u) → Trace w B u → Trace w B (neg u)
  | sum {B : ℕ} {u v : Code} : Out w B (add u v) → Trace w (B+3) u → Trace w (B+3) v →
      Trace w B (add u v)
  | prod {B : ℕ} {u v : Code} :
      Out w B (mul u v) → ∀ g, g = extra (u.bound+v.bound+1) → B+g+g ≤ 2*w →
      Trace w (B+g) u → Trace w (B+g) v → Trace w B (mul u v)

structure Budget (u : Code) (e : ℕ) : Prop where
  cap : Cap u.bound e
  good : ∃ z, Good u z
  run : ∀ {w B}, B+e ≤ w → Trace w B u

theorem outOf {z : ℂ} (h : Good u z) (hc : Cap u.bound e) (hw : B+e ≤ w) :
    Out w B u := by
  refine ⟨by omega,hc.enlarge (by omega),signedCap (B:=B) (c:=e+1) ?_ (by omega)⟩
  apply (h.approxNorm B).trans
  have ha : u.bound+1 ≤ 2^(e+1) := hc.plus capOne |>.enlarge (by omega)
  exact_mod_cast ha

theorem Budget.widen (hu : Budget u e) (h : e ≤ f) : Budget u f :=
  ⟨hu.cap.enlarge h,hu.good, fun hw => hu.run (by omega)⟩

theorem lit (h : Cap a e) : Budget (num a) e :=
  ⟨h,⟨_,goodNum a⟩,fun hw => .lit (outOf (goodNum a) h hw)⟩

theorem unit : Budget imag 0 :=
  ⟨capOne,⟨_,goodImag⟩,fun hw => .unit (outOf goodImag capOne hw)⟩

theorem rot (hn : 0 < n) (h : Cap n e) (i : ℕ) : Budget (phase n i) e := by
  have hc : Cap (phase n i).bound e := capOne.enlarge (by omega)
  refine ⟨hc,⟨_,goodPhase hn i⟩,fun hw => .root (outOf (goodPhase hn i) hc hw)
    (phaseFits hn (h.enlarge (by omega)) (by omega) i)⟩

theorem Budget.flip (hu : Budget u e) : Budget (neg u) e := by
  obtain ⟨z,h⟩ := hu.good
  exact ⟨hu.cap,⟨_,h.negate⟩,fun hw => .opposite (outOf h.negate hu.cap hw) (hu.run hw)⟩

theorem Budget.plus (hu : Budget u e) (hv : Budget v f) :
    Budget (add u v) (max e f + 3) := by
  obtain ⟨z,h⟩ := hu.good
  obtain ⟨y,g⟩ := hv.good
  have hc : Cap (add u v).bound (max e f+3) := (hu.cap.plus hv.cap).enlarge (by omega)
  exact ⟨hc,⟨_,h.plus g⟩,fun hw => .sum (outOf (h.plus g) hc hw)
    (hu.run (by omega)) (hv.run (by omega))⟩

theorem Budget.minus (hu : Budget u e) (hv : Budget v f) :
    Budget (sub u v) (max e f + 3) := hu.plus hv.flip

theorem Budget.times (hu : Budget u e) (hv : Budget v f) :
    Budget (mul u v) (2*max e f + 5) := by
  obtain ⟨z,h⟩ := hu.good
  obtain ⟨y,g⟩ := hv.good
  have hc : Cap (mul u v).bound (2*max e f+5) := (hu.cap.times hv.cap).enlarge (by omega)
  have he := ((hu.cap.plus hv.cap).plus capOne).extraBound
  exact ⟨hc,⟨_,h.product g⟩,fun hw => .prod (outOf (h.product g) hc hw) _ rfl (by omega)
    (hu.run (by omega)) (hv.run (by omega))⟩

