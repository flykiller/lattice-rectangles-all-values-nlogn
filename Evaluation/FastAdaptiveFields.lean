import FastAdaptiveRegular
import FastBlockWidths

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace LogWidth
variable {X Y Z B m r : ℕ → ℕ}

theorem snap (ht : LogWidth X) : LogWidth (fun N ↦ Online.snapCap N (X N)) := by
  have hh := (ht.mul ht).add (ht.mul ht)
  exact ((fixed 2).mul (hh.mul snapScale)).add hh

theorem shift (ht : LogWidth X) : LogWidth (fun N ↦ Online.offsetCap N (X N)) :=
  (((fixed 3).mul ht).mul (fixed 1)).add (ht.snap.add ht.snap)

theorem triangle (hx : LogWidth X) (hb : LogWidth B) (i : ℕ) :
    LogWidth (fun N ↦ Online.tri (X N) (B N) i) := by
  have h := (fixed 3).mul hx
  unfold Online.tri
  refine total (i+1) ?_
  intro j _
  have ht := ((fixed 3).mul (h.pow j)).mul (h.pow (i-j))
  exact ((fixed 3).mul (((fixed 3).mul ht).mul (fixed (i.choose j)))).mul hb

theorem pole (hx : LogWidth X) (hb : LogWidth B) (hr : LogWidth r) (n q : ℕ) (e : Fin 2) :
    LogWidth (fun N ↦ Online.poleMax n q (X N) (B N) (r N) e) := by
  unfold Online.poleMax
  refine ((fixed 3).mul (((fixed 3).mul hr).pow (e.val+1))).mul (total q ?_)
  intro i _
  exact (fixed (3*(Fields.signed (Fields.inverseCoeff n e i)).cap)).mul (triangle hx hb i)

theorem polynomial (hm : LogWidth m) (hx : LogWidth X) (hb : LogWidth B) (hz : LogWidth Z)
    (n : ℕ) : LogWidth (fun N ↦ Online.polyMax n N (m N) (X N) (B N) (Z N)) := by
  unfold Online.polyMax
  refine total n ?_
  intro i _
  have hr := ((fixed 16).mul radius).pow i
  have h := (fixed 3).mul (((fixed 3).mul hm).mul hr)
  refine h.mul (((fixed 3).mul (((fixed 3).mul hz).pow i)).mul (total (i+1) ?_))
  intro j _
  exact (fixed (3*i.choose j)).mul (triangle hx hb j)

theorem fieldSize (hm : LogWidth m) (hy : LogWidth Y) (hb : LogWidth B) (n q : ℕ) (w : Bool) :
    LogWidth (fun N ↦ Online.fieldCap n q N (m N) (Y N) (B N) w) := by
  have hv := (phase hy hy).mul hy
  have hc := ((fixed 9).mul denominatorSize).mul denominatorSize
  have hr := ((fixed 3).mul (((hc.mul (fixed 1)).pow 1).add (fixed 1))).mul (fixed 1)
  have ht := pole hv.shift (hb.add hb) hr n q (if w then 1 else 0)
  have hp := polynomial hm hv.shift (hb.add hb) ((fixed (3*8)).mul hv) n
  have ha := ((fixed 3).mul (((fixed 3).mul hy).mul (fixed 1))).mul (ht.add hp)
  exact (ha.add ha).add ha

theorem endpoint (hm : LogWidth m) (A : ℕ → PreparedZ)
    (hi : ∀ N, (A N).plans = Level.precompute N (A N).boxes)
    (ht : ∀ N, 2^32 ≤ N → Online.boxCap (A N).boxes ≤ 2^Words.boxSigned N)
    (n q : ℕ) (w : Bool) : LogWidth (fun N ↦ Online.endpointCap n q N (m N) (A N) w) := by
  have hy : LogWidth (fun N ↦ Online.maxChart (A N).plans) := by
    refine ⟨151, fun N hn ↦ ?_⟩
    change Online.maxChart (A N).plans ≤ _
    rw [hi]
    exact chartMaximum hn _
  have hb : LogWidth (fun N ↦ Online.boxCap (A N).boxes) :=
    ⟨Words.boxSlope + Words.boxIntercept, fun N hn ↦
      (ht N hn).trans (Nat.pow_le_pow_right (by decide) (signedBoxLinear N))⟩
  have h := fieldSize hm hy hb n q w
  exact (h.add h).add h

end LogWidth

theorem fieldPrecision {n : ℕ} (hn : 0 < n) (w : Bool) (q : ℕ) (A : ℕ → PreparedZ)
    (hi : ∀ N, (A N).plans = Level.precompute N (A N).boxes)
    (ht : ∀ N, 2^32 ≤ N → Online.boxCap (A N).boxes ≤ 2^Words.boxSigned N) :
    ∃ k : ℕ, ∀ N, 2^32 ≤ N →
      let f := Online.endpointCap n q N (Interp.mass n (nodeSamples n N w)) (A N) w
      coeffBits N + 7 + extra (f+f) ≤ k * precision N := by
  have h := LogWidth.endpoint (sampleMass hn w) A hi ht n q w
  exact (h.add h).adaptive

end Rectangles.Analysis.Digits.Fast.RegularCount
