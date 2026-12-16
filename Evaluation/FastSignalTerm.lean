import FastSignalBlendCode

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

structure Tables where
  intervals : Direct.Four
  windows : Panel.Cache

def tables (N g : ℕ) : Tables :=
  ⟨RadialNode.prepare N,Panel.prepare N g (Panel.storedBits N g)⟩

def fractions (N : ℕ) (f : Pairing Series.Fraction) : Pairing Digits.Code :=
  fun a b => fraction N (f a b)

def sampleTerm (N g : ℕ) (T : Tables) (s j : ℕ) :=
  let X := fractions N (first T.intervals N.sqrt s j)
  let Y := fractions N (second T.intervals N.sqrt s j)
  let D := multiplierAt N g T.windows s j
  let V := blendCode N.sqrt j D X Y
  joinChannels (V false) (V true)

noncomputable def target (N s j : ℕ) := pack (contribution N s j false) (contribution N s j true)

theorem termStable (hn : 2^32 ≤ N) (hs : s < grid N) (hj : j ∈ keys N s) (g : ℕ) :
    Stable (precision N) (g*precision N) (5*precision N) (10*precision N+halfBits (precision N)+6) (sampleTerm N g (tables N g) s j) (target N s j) := by
  obtain ⟨hi,ha⟩ := mem_filter.mp hj
  let U := first (RadialNode.prepare N) N.sqrt s j
  let V := second (RadialNode.prepare N) N.sqrt s j
  have hx (a b : Bool) : Stable (precision N) (g*precision N) (2*precision N-6) 0 (fractions N U a b)
      (interpret U a b) := fractionStable hn hs (le_refl 1) (leftLimit _ _) _ _ _
  have hy (a b : Bool) : Stable (precision N) (g*precision N) (2*precision N-6) 0 (fractions N V a b)
      (interpret V a b) := fractionStable hn hs (le_max_left _ _) (rightLimit hi) _ _ _
  obtain ⟨hu,hv⟩ := computedMultipliers hn hi ha g
  obtain ⟨hm,hp⟩ := blendStable hn hi hu hv hx hy
  exact packedStable hm hp

end Rectangles.Analysis.Digits.Fast.Signal
