import FastExactColumn

namespace Rectangles.Analysis.Digits.Fast.Exact
open Line Line.Fixed Safe Finset Far Line.ZTransform
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open Spread Spread.TwoPass
open scoped Classical

def row (N : ℕ) (w : Bool) : Source → VecZ :=
  if w then (input N).highOrder else (input N).low

theorem rowOK (hn : 2^32 ≤ N) (w : Bool) : Transfer.Accurate N w (row N w) := by
  cases w
  · exact (inputOK hn).low
  · exact (inputOK hn).highOrder

theorem packetWidth (hn : 2^32 ≤ N) (w : Bool) {u : Source} (hu : u ∈ Spread.sources N) :
    Fixed.fits (35*precision N+473) (row N w u) := by
  have hn' : 2 ≤ N := by omega
  exact signedCap (Transfer.shiftedBound hn' w (rowOK hn w) hu)
    (by have := inputWidth hn'; omega)

theorem positionWidth (hn : 2^32 ≤ N) (w : Bool) {u : Source} (hu : u ∈ Spread.sources N) :
    let a := Transfer.packet N (row N w) u
    0 < a.d ∧ a.d ≤ 4*N ∧ 0 ≤ a.a ∧ a.a ≤ 64*(N:ℤ)^2 := by
  obtain ⟨hl,hh⟩ := mem_Ico.mp (mem_sigma.mp hu).1
  have ht := Nat.sqrt_le_self N
  have hv : Poles.val u.2 < u.1 := by
    let _ : NeZero u.1 := ⟨by omega⟩
    exact ZMod.val_lt _
  have hs : Spread.size N ≤ 16*N := by
    rw [← MainFFT.sizeEq]
    exact (Front.sizes (N := N) (by omega)).2.1
  simp only [Transfer.packet]
  have hm := Nat.mul_le_mul hs (by omega : Poles.val u.2 ≤ 4*N)
  refine ⟨by exact_mod_cast hl,by exact_mod_cast (show u.1 ≤ 4*N by omega),by positivity,?_⟩
  exact_mod_cast (hm.trans_eq (by ring : 16*N*(4*N) = 64*N^2))

end Rectangles.Analysis.Digits.Fast.Exact
