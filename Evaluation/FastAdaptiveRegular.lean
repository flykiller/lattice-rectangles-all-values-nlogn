import FastAdaptiveData

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
set_option maxHeartbeats 600000

namespace LogWidth
variable {i u m : ℕ → ℕ}

theorem phase (hi : LogWidth i) (hu : LogWidth u) :
    LogWidth (fun N ↦ Online.phaseCap N (i N) (u N)) := by
  have hc := ((fixed 2).mul bitCount).add (fixed 69)
  have he := (gridSize.mul hi).add (hu.mul denominatorSize)
  exact ((hi.mul hc).mul denominatorSize).add ((he.mul (fixed 9)).mul modulusSize)

theorem powerTable {T : ℕ → RowTables} {n : ℕ} (ht : ∀ N, (T N).powers = makePowers N n) :
    LogWidth (fun N ↦ Online.square id (T N).powers) := by
  refine ⟨n+2, fun N _ ↦ ?_⟩
  change Online.square id (T N).powers ≤ 2^((n+2)*precision N)
  rw [ht]
  exact momentMaximum n N

theorem regularSize (n : ℕ) {T : ℕ → RowTables}
    (ht : ∀ N, (T N).powers = makePowers N n) (hm : LogWidth m) :
    LogWidth (fun N ↦ Online.regularCap n N (m N) (T N)) := by
  have hv := powerTable ht
  have hx := (fixed (3*8)).mul (phase root tags)
  have hu := (((fixed 3).mul (root.add (fixed 1))).mul hv).add (((fixed 3).mul root).mul hv)
  have hx' := (fixed 3).mul hx
  have hr := (fixed 16).mul radius
  simp only [Online.regularCap]
  refine total n ?_
  intro j _
  refine ((fixed 3).mul (((fixed 3).mul hm).mul (hr.pow j))).mul (total (j+1) ?_)
  intro k _
  have hz := ((fixed 3).mul (((fixed 3).mul (hx'.pow k)).mul (hx'.pow (j-k)))).mul
    (fixed (j.choose k))
  exact ((fixed 3).mul hz).mul hu

end LogWidth

theorem regularPrecision {n : ℕ} (hn : 0 < n) (w : Bool) {T : ℕ → RowTables}
    (ht : ∀ N, (T N).powers = makePowers N n) :
    ∃ k : ℕ, ∀ N, 2^32 ≤ N →
      coeffBits N + 7 + extra (Online.regularCap n N (Interp.mass n (nodeSamples n N w)) (T N))
        ≤ k * precision N :=
  (LogWidth.regularSize n ht (sampleMass hn w)).adaptive

end Rectangles.Analysis.Digits.Fast.RegularCount
